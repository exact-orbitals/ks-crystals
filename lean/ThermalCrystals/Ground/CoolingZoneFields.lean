import ThermalCrystals.ContinuumTargetRepresentedResidual
import ThermalCrystals.QuotientUniformNegative
import ThermalCrystals.Ground.CoolingExtraction
import ThermalCrystals.Ground.CoolingMoments

/-!
# Fixed-target cooling bound from zone field bounds

Polynomial
orbital bounds, summed over bands with the Fermi weights, give τ ∈ L³ and e ∈ L^∞; the orbital
product rule then bounds `v - Δd/(4d)` in L³ and `v` in L², independently of β.

* `cubic_bound_integral_weighted`: Minkowski's inequality for the L³ norm of an L²-valued
  Bochner integral with an integrable (not uniform) bound on the fibres.
* `fixedTargetCoolingBound_of_residual`: the L² half of `FixedTargetCoolingBound` follows from
  its L³ residual half.
* `fixedTargetCoolingBound_of_zone_fields`: `FixedTargetCoolingBound` follows from
  cooling-uniform L³ bounds on the zone kinetic field τ and the zone energy field e.

The reduction to orbital bounds is in `Ground/CoolingOrbitalBounds.lean`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
noncomputable section
namespace ThermalCrystals.Ground
open ContinuumTarget

local notation "V" => Lp ℝ 2 μcell

private def cubicSub (K : ℝ) : Set V :=
  {f | eLpNorm (f : Cell → ℝ) 3 μcell ≤ ENNReal.ofReal K}

private theorem closed_cubicSub (K : ℝ) : IsClosed (cubicSub K) := by
  refine IsSeqClosed.isClosed fun f v hf lim => ?_
  exact eLpNorm_le_of_tendstoInMeasure (.of_forall hf) (tendstoInMeasure_of_tendsto_Lp lim)
    (fun n => Lp.aestronglyMeasurable (f n))

private theorem convex_cubicSub (K : ℝ) : Convex ℝ (cubicSub K) := by
  intro u hu v hv a b ha hb hab
  have rep : ⇑(a • u + b • v : V) =ᵐ[μcell] (a • (u:Cell→ℝ)) + b • (v:Cell→ℝ) := by
    filter_upwards [Lp.coeFn_add (a • u) (b • v), Lp.coeFn_smul a u,Lp.coeFn_smul b v] with x hs h₁ h₂
    exact hs.trans (congrArg₂ (·+·) h₁ h₂)
  change eLpNorm _ 3 μcell ≤ ENNReal.ofReal K
  rw [eLpNorm_congr_ae rep]
  apply (eLpNorm_add_le (by norm_num : 1 ≤ (3:ℝ≥0∞))).trans
  rw [eLpNorm_const_smul,eLpNorm_const_smul,← ofReal_norm,← ofReal_norm,
    Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
  apply (add_le_add (mul_le_mul' le_rfl hu) (mul_le_mul' le_rfl hv)).trans_eq
  rw [←add_mul,←ENNReal.ofReal_add ha hb,hab,ENNReal.ofReal_one,one_mul]

private theorem eLpNorm_smul_V (c : ℝ) (y : V) :
    eLpNorm ((c • y : V) : Cell → ℝ) 3 μcell = ‖c‖ₑ * eLpNorm (y : Cell → ℝ) 3 μcell := by
  rw [eLpNorm_congr_ae (Lp.coeFn_smul c y), eLpNorm_const_smul]

/-- Minkowski's integral inequality for the L³ norm of an L²-valued Bochner integral, with an
integrable bound on the L³ norms of the integrand. -/
theorem cubic_bound_integral_weighted {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → V} (hf : Integrable f P) {K : Ω → ℝ} (hK : Integrable K P)
    (hK0 : ∀ᵐ t ∂P, 0 ≤ K t)
    (bound : ∀ᵐ t ∂P, eLpNorm (f t : Cell → ℝ) 3 μcell ≤ ENNReal.ofReal (K t)) :
    eLpNorm ((∫ t, f t ∂P : V) : Cell → ℝ) 3 μcell ≤ ENNReal.ofReal (∫ t, K t ∂P) := by
  set c := ∫ t, K t ∂P with hcdef
  have hc0 : 0 ≤ c := integral_nonneg_of_ae hK0
  -- fibres with zero bound vanish
  have zero_of (t : Ω) (h : eLpNorm (f t : Cell → ℝ) 3 μcell ≤ ENNReal.ofReal (K t))
      (hk : K t ≤ 0) : f t = 0 := by
    rw [ENNReal.ofReal_of_nonpos hk, nonpos_iff_eq_zero] at h
    rw [Lp.eq_zero_iff_ae_eq_zero]
    exact (eLpNorm_eq_zero_iff (by norm_num)).mp h
  rcases hc0.eq_or_lt with hc | hc
  · have hKz : K =ᵐ[P] 0 := (integral_eq_zero_iff_of_nonneg_ae hK0 hK).mp hc.symm
    have hfz : f =ᵐ[P] 0 := by
      filter_upwards [hKz, bound] with t ht hb
      exact zero_of t hb (by simp [ht])
    rw [integral_congr_ae hfz]
    simp only [Pi.zero_apply, integral_zero]
    rw [eLpNorm_congr_ae (Lp.coeFn_zero ℝ 2 μcell)]
    simp
  -- weighted probability measure
  let κ := hK.1.mk K
  have hκ : K =ᵐ[P] κ := hK.1.ae_eq_mk
  let w : Ω → ℝ≥0 := fun t => Real.toNNReal (κ t)
  have hw : Measurable w := hK.1.stronglyMeasurable_mk.measurable.real_toNNReal
  have hwK : ∀ᵐ t ∂P, (w t : ℝ) = K t := by
    filter_upwards [hκ, hK0] with t h1 h2
    simp only [w, ← h1, Real.coe_toNNReal _ h2]
  let g : Ω → V := fun t => ((w t : ℝ))⁻¹ • f t
  have hfg : f =ᵐ[P] fun t => (w t : ℝ) • g t := by
    filter_upwards [hwK, bound] with t h1 hb
    rcases (w t).coe_nonneg.eq_or_lt with h0 | h0
    · have := zero_of t hb (by rw [← h1, ← h0])
      simp [g, this]
    · simp only [g, smul_smul, mul_inv_cancel₀ h0.ne', one_smul]
  let ν := P.withDensity fun t => (w t : ℝ≥0∞)
  have hνuniv : ν univ = ENNReal.ofReal c := by
    simp only [ν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [hcdef, ofReal_integral_eq_lintegral_ofReal hK hK0]
    apply lintegral_congr_ae
    filter_upwards [hwK] with t ht
    rw [← ht, ENNReal.ofReal_coe_nnreal]
  have hcpos : ENNReal.ofReal c ≠ 0 := by simpa using hc
  let ν' := (ENNReal.ofReal c)⁻¹ • ν
  have : IsProbabilityMeasure ν' := ⟨by
    simp only [ν', smul_apply, hνuniv, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hcpos ENNReal.ofReal_ne_top⟩
  have hgν : Integrable g ν :=
    (integrable_withDensity_iff_integrable_smul hw).mpr (hf.congr hfg)
  have hgν' : Integrable g ν' := hgν.smul_measure (ENNReal.inv_ne_top.mpr hcpos)
  have hint : (∫ t, f t ∂P) = c • ∫ t, g t ∂ν' := by
    rw [integral_congr_ae hfg]
    rw [show (∫ t, (w t : ℝ) • g t ∂P) = ∫ t, g t ∂ν from
      (integral_withDensity_eq_integral_smul hw g).symm]
    simp only [ν', integral_smul_measure, smul_smul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hc0, mul_inv_cancel₀ hc.ne', one_smul]
  have hmem : ∀ᵐ t ∂ν', g t ∈ cubicSub 1 := by
    have hP : ∀ᵐ t ∂P, g t ∈ cubicSub 1 := by
      filter_upwards [hwK, bound] with t h1 hb
      change eLpNorm ((g t : V) : Cell → ℝ) 3 μcell ≤ ENNReal.ofReal 1
      simp only [g]
      rw [eLpNorm_smul_V]
      rcases (w t).coe_nonneg.eq_or_lt with h0 | h0
      · rw [← h0, inv_zero]; simp
      · rw [h1] at h0 ⊢
        rw [Real.eNorm_of_nonneg (inv_nonneg.mpr h0.le), ENNReal.ofReal_one]
        calc ENNReal.ofReal (K t)⁻¹ * eLpNorm (f t : Cell → ℝ) 3 μcell
            ≤ ENNReal.ofReal (K t)⁻¹ * ENNReal.ofReal (K t) := mul_le_mul' le_rfl hb
          _ = 1 := by
            rw [← ENNReal.ofReal_mul (inv_nonneg.mpr h0.le), inv_mul_cancel₀ h0.ne',
              ENNReal.ofReal_one]
    have hν : ∀ᵐ t ∂ν, g t ∈ cubicSub 1 := (withDensity_absolutelyContinuous _ _).ae_le hP
    exact Measure.ae_mono' Measure.smul_absolutelyContinuous hν
  have hy := (convex_cubicSub 1).integral_mem (closed_cubicSub 1) hmem hgν'
  change eLpNorm _ 3 μcell ≤ _
  rw [hint, eLpNorm_smul_V, Real.eNorm_of_nonneg hc0]
  change eLpNorm ((∫ t, g t ∂ν' : V) : Cell → ℝ) 3 μcell ≤ ENNReal.ofReal 1 at hy
  calc ENNReal.ofReal c * eLpNorm ((∫ t, g t ∂ν' : V) : Cell → ℝ) 3 μcell
      ≤ ENNReal.ofReal c * ENNReal.ofReal 1 := mul_le_mul' le_rfl hy
    _ = ENNReal.ofReal c := by simp

/-- The L² half of the cooling bound follows from its L³ residual half, because the fixed
singular part `g/(4n)` lies in L². -/
theorem fixedTargetCoolingBound_of_residual (A : Lattice) {n g : Cell → ℝ}
    (hn : AEStronglyMeasurable n μcell) {m : ℝ} (hm : 0 < m) (floor : ∀ x, m ≤ n x)
    (hg : MemLp g 2 μcell)
    (h : ∃ β₀ > (0:ℝ), ∃ C : ℝ, ∀ {β : ℝ}, β₀ ≤ β → ∀ v : V, BlochFDRep A β 0 v n →
      eLpNorm (fun x => v x - g x / (4 * n x)) 3 μcell ≤ ENNReal.ofReal C) :
    FixedTargetCoolingBound A n g := by
  obtain ⟨β₀,hβ₀,C,hC⟩ := h
  let C' := max C 0
  have hK : eLpNorm g 2 μcell < ⊤ := hg.eLpNorm_lt_top
  let W := C' + 1/(4*m) * (eLpNorm g 2 μcell).toReal
  refine ⟨β₀,hβ₀,W,C,fun {β} hβ v B => ⟨?_,hC hβ v B⟩⟩
  have hr : eLpNorm (fun x => v x - g x / (4 * n x)) 3 μcell ≤ ENNReal.ofReal C' :=
    (hC hβ v B).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have H := (Interior.potential_two_of_residual (v := (v : Cell → ℝ)) hm hn (.of_forall floor)
    (le_refl (2:ℝ≥0∞)) (by norm_num : (2:ℝ≥0∞) ≤ 3) hK ENNReal.ofReal_lt_top le_rfl hr).2.1
  refine H.trans (le_of_eq ?_)
  have hm4 : (0:ℝ) ≤ 1/(4*m) := by positivity
  rw [ENNReal.ofReal_add (le_max_right _ _) (mul_nonneg hm4 ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul hm4, ENNReal.ofReal_toReal hK.ne]

/-- Pointwise algebra of the product rule: the residual is `(e - τ)/n`. -/
private theorem residual_of_product {v g n e τ : Cell → ℝ}
    (hv : AEStronglyMeasurable v μcell) (hg : AEStronglyMeasurable g μcell)
    (hn : AEStronglyMeasurable n μcell) {m : ℝ} (hm : 0 < m) (floor : ∀ x, m ≤ n x)
    (hem : AEStronglyMeasurable e μcell) (hτm : AEStronglyMeasurable τ μcell)
    (eqn : ∀ᵐ x ∂μcell, g x/4 = v x*n x + τ x - e x) {T : ℝ}
    (hτ : eLpNorm τ 3 μcell ≤ ENNReal.ofReal T) (he : eLpNorm e 3 μcell ≤ ENNReal.ofReal T) :
    eLpNorm (fun x => v x - g x / (4 * n x)) 3 μcell ≤
      ENNReal.ofReal (m⁻¹ * (max T 0 + max T 0)) := by
  have hpt : ∀ᵐ x ∂μcell, ‖v x - g x / (4 * n x)‖ ≤ ‖m⁻¹ * (‖e x‖ + ‖τ x‖)‖ := by
    filter_upwards [eqn] with x hx
    have hnx := hm.trans_le (floor x)
    have heq : v x - g x / (4 * n x) = (e x - τ x) / n x := by
      have h4 : g x / (4 * n x) * n x = g x / 4 := by
        rw [div_mul_eq_mul_div, mul_comm 4 (n x), ← div_div, mul_div_cancel_right₀ _ hnx.ne']
      rw [eq_div_iff hnx.ne', sub_mul, h4]
      linarith
    have h0 : 0 ≤ m⁻¹ * (‖e x‖ + ‖τ x‖) := by positivity
    rw [heq, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hnx, abs_of_nonneg h0,
      div_eq_inv_mul]
    apply mul_le_mul (inv_anti₀ hm (floor x)) _ (abs_nonneg _) (inv_nonneg.mpr hm.le)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact abs_sub _ _
  have hrm : AEStronglyMeasurable (fun x => v x - g x / (4 * n x)) μcell :=
    (show AEMeasurable (fun x => v x - g x / (4 * n x)) μcell by
      have := hv.aemeasurable; have := hg.aemeasurable; have := hn.aemeasurable
      fun_prop).aestronglyMeasurable
  refine (eLpNorm_mono_ae hrm hpt).trans ?_
  have hsum : eLpNorm (fun x => ‖e x‖ + ‖τ x‖) 3 μcell ≤
      ENNReal.ofReal (max T 0) + ENNReal.ofReal (max T 0) := by
    have hadd := eLpNorm_add_le (f := fun x => ‖e x‖) (g := fun x => ‖τ x‖) (p := 3) (μ := μcell)
      (by norm_num)
    refine hadd.trans (add_le_add ?_ ?_)
    · refine (eLpNorm_mono hem.norm fun x => (norm_norm (e x)).le).trans ?_; exact he.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    · refine (eLpNorm_mono hτm.norm fun x => (norm_norm (τ x)).le).trans ?_; exact hτ.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  calc eLpNorm (fun x => m⁻¹ * (‖e x‖ + ‖τ x‖)) 3 μcell
      = ‖m⁻¹‖ₑ * eLpNorm (fun x => ‖e x‖ + ‖τ x‖) 3 μcell :=
        eLpNorm_const_smul (m⁻¹) (fun x => ‖e x‖ + ‖τ x‖) 3 μcell
    _ ≤ ENNReal.ofReal m⁻¹ * (ENNReal.ofReal (max T 0) + ENNReal.ofReal (max T 0)) := by
        rw [Real.eNorm_of_nonneg (inv_nonneg.mpr hm.le)]
        exact mul_le_mul' le_rfl hsum
    _ = ENNReal.ofReal (m⁻¹ * (max T 0 + max T 0)) := by
        rw [ENNReal.ofReal_mul (inv_nonneg.mpr hm.le),
          ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]

/-- The cubic residual of an exact representation is controlled by the L³ norms of its zone
kinetic field τ and zone energy field e, through the orbital product rule
`Δn/4 = v n + τ - e`. -/
theorem fixedTargetCoolingBound_of_zone_fields (A : Lattice) {n g : Cell → ℝ}
    (hn : AEStronglyMeasurable n μcell) {m : ℝ} (hm : 0 < m) (floor : ∀ x, m ≤ n x)
    (lap : IsLaplacian A n g) (hg : MemLp g 2 μcell)
    (h : ∃ β₀ > (0:ℝ), ∃ T : ℝ, ∀ {β : ℝ}, β₀ ≤ β → ∀ (v : V) (B : BlochFDRep A β 0 v n),
      eLpNorm ((physicalZoneField A (fun k : BZ => kineticFibre (B.E k.val) β 0) : V) : Cell → ℝ)
          3 μcell ≤ ENNReal.ofReal T ∧
      eLpNorm (fun x => physicalZoneField A (fun k : BZ => energyFibre (B.E k.val) β 0) x)
          3 μcell ≤ ENNReal.ofReal T) :
    FixedTargetCoolingBound A n g := by
  obtain ⟨β₀,hβ₀,T,hT⟩ := h
  refine fixedTargetCoolingBound_of_residual A hn hm floor hg
    ⟨β₀,hβ₀,m⁻¹ * (max T 0 + max T 0),fun {β} hβ v B => ?_⟩
  obtain ⟨hτ,he⟩ := hT hβ v B
  have eqn := physical_forward_orbital_eq (hβ₀.trans_le hβ) B lap
  exact residual_of_product (Lp.aestronglyMeasurable v) hg.aestronglyMeasurable hn hm floor
    (ContinuousMap.continuous _).aestronglyMeasurable (Lp.aestronglyMeasurable _) (eqn.mono fun _ hx => hx.2) hτ he

end ThermalCrystals.Ground
