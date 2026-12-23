module

public import ThermalCrystals.Ground.LocalNeutralityGauss
public import ThermalCrystals.Ground.BallCover
public import ThermalCrystals.Ground.CountMoment
public import ThermalCrystals.Ground.NuclearFieldBound
public import ThermalCrystals.Ground.LocalKineticEnergy
public import ThermalCrystals.Ground.LocalPairEnergy
public import ThermalCrystals.SmearRadius

/-!
# Local neutrality in expectation

The expected value of `∑ᵢ ψ(xᵢ - c)` over the electrons, for a cutoff `ψ` in a ball, differs from
the value for a uniform density by at most a multiple of the square root of the expected field
energy in the ball plus a term for the smearing of the charges. This follows from Gauss' law for
each configuration. Fixed charges, such as the nuclei, may be present. The cutoffs in use are `v ↦
ψ (D⁻¹ • v)` for a `C¹` function `ψ` that vanishes outside the closed ball of radius 2.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal ContDiff

namespace ThermalCrystals.Ground

open Interacting

namespace Transport

open LocalEnergy

private theorem electronCharges_sum {n : ℕ} (x : Fin n → Cell × Fin 2) :
    ((electronCharges x).map Prod.fst).sum = -(n : ℝ) := by
  simp [electronCharges, List.map_ofFn, Function.comp_def]

theorem volume_closedBall_eq {R : ℝ} (hR : 0 ≤ R) :
    volume.real (closedBall (0 : Phys) R) = R ^ 3 * volume.real (ball (0 : Phys) 1) := by
  rw [Measure.addHaar_real_closedBall volume (0 : Phys) hR, finrank_euclideanSpace_fin]

/-! ## Rescaling a function -/

/-- A compactly supported `C¹` function is Lipschitz. -/
theorem exists_lipschitz_of_compact {ψ : Phys → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hc : HasCompactSupport ψ) : ∃ K : ℝ, ∀ u v, |ψ u - ψ v| ≤ K * ‖u - v‖ := by
  obtain ⟨K, hK⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hψ.continuous_fderiv (by simp))
  refine ⟨K, fun u v => ?_⟩
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := ψ) (s := univ)
    (fun x _ => (hψ.differentiable (by simp)) x) (fun x _ => hK x) convex_univ (mem_univ v)
    (mem_univ u)
  rwa [Real.norm_eq_abs] at h

theorem comp_smul_contDiff {ψ : Phys → ℝ} (hψ : ContDiff ℝ 1 ψ) (D : ℝ) :
    ContDiff ℝ 1 fun v : Phys => ψ (D⁻¹ • v) :=
  hψ.comp (contDiff_const_smul D⁻¹)

theorem comp_smul_eq_zero {ψ : Phys → ℝ} (hsupp : ∀ v, 2 < ‖v‖ → ψ v = 0) {D : ℝ}
    (hD : 0 < D) (v : Phys) (hv : 2 * D < ‖v‖) : ψ (D⁻¹ • v) = 0 := by
  apply hsupp
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hD), lt_inv_mul_iff₀ hD]
  linarith

theorem comp_smul_lipschitz {ψ : Phys → ℝ} {K : ℝ}
    (hK : ∀ u v, |ψ u - ψ v| ≤ K * ‖u - v‖) {D : ℝ} (hD : 0 < D) (u v : Phys) :
    |ψ (D⁻¹ • u) - ψ (D⁻¹ • v)| ≤ K / D * ‖u - v‖ := by
  have h := hK (D⁻¹ • u) (D⁻¹ • v)
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hD)] at h
  refine h.trans_eq ?_
  field_simp

theorem integral_comp_inv_smul (ψ : Phys → ℝ) {D : ℝ} (hD : 0 < D) :
    ∫ v, ψ (D⁻¹ • v) = D ^ 3 * ∫ v, ψ v := by
  rw [Measure.integral_comp_smul volume ψ D⁻¹, finrank_euclideanSpace_fin, inv_pow, inv_inv,
    abs_of_pos (pow_pos hD 3), smul_eq_mul]

/-! ## Expectations -/

/-- A bound `x ≤ κ (Q/t + tP)/2 + d` for every `t > 0` gives `x ≤ κ √(PQ) + d`. -/
private theorem le_sqrt_of_forall_pos {x κ d P Q : ℝ} (hκ : 0 ≤ κ) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (h : ∀ t : ℝ, 0 < t → x ≤ κ * ((Q / t + t * P) / 2) + d) :
    x ≤ κ * Real.sqrt (P * Q) + d := by
  rcases hP.eq_or_lt with hP0 | hP0
  · rw [← hP0, zero_mul, Real.sqrt_zero, mul_zero, zero_add]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hκQ : 0 ≤ κ * Q := mul_nonneg hκ hQ
    have ht : 0 < κ * Q / ε + 1 := by positivity
    have h1 := h _ ht
    rw [← hP0, mul_zero, add_zero] at h1
    have h2 : κ * (Q / (κ * Q / ε + 1) / 2) ≤ ε := by
      rw [div_div, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      have e : ε * (κ * Q / ε) = κ * Q := by field_simp
      nlinarith
    linarith
  rcases hQ.eq_or_lt with hQ0 | hQ0
  · rw [← hQ0, mul_zero, Real.sqrt_zero, mul_zero, zero_add]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hκP : 0 ≤ κ * P := mul_nonneg hκ hP
    have hden : 0 < κ * P + 1 := by positivity
    have ht : 0 < ε / (κ * P + 1) := by positivity
    have h1 := h _ ht
    rw [← hQ0, zero_div, zero_add] at h1
    have h2 : κ * (ε / (κ * P + 1) * P / 2) ≤ ε := by
      have e : κ * (ε / (κ * P + 1) * P / 2) = ε * (κ * P) / ((κ * P + 1) * 2) := by
        field_simp
      rw [e, div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg hε.le hκP]
    linarith
  · have hPQ : 0 < P * Q := mul_pos hP0 hQ0
    have hs0 : 0 < Real.sqrt (P * Q) := Real.sqrt_pos.mpr hPQ
    have hss : Real.sqrt (P * Q) * Real.sqrt (P * Q) = P * Q := Real.mul_self_sqrt hPQ.le
    have h1 := h (Real.sqrt (P * Q) / P) (div_pos hs0 hP0)
    have e1 : Q / (Real.sqrt (P * Q) / P) = Real.sqrt (P * Q) := by
      rw [div_div_eq_mul_div, div_eq_iff hs0.ne']
      linarith
    have e2 : Real.sqrt (P * Q) / P * P = Real.sqrt (P * Q) := div_mul_cancel₀ _ hP0.ne'
    rw [e1, e2, add_self_div_two] at h1
    exact h1

/-- The integral of a nonnegative measurable function that is pointwise below a combination of two
nonnegative functions with bounded lower integrals. Only the second of the two functions has to be
measurable. -/
private theorem integral_le_of_two_bounds {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {h f g : α → ℝ} (hh : AEStronglyMeasurable h μ) (hh0 : ∀ x, 0 ≤ h x)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (hg : Measurable g) {κ β γ F N : ℝ}
    (hκ : 0 ≤ κ) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hF0 : 0 ≤ F) (hN0 : 0 ≤ N)
    (hle : ∀ x, h x ≤ κ * f x + β * g x + γ)
    (hF : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal F)
    (hN : ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≤ ENNReal.ofReal N) :
    ∫ x, h x ∂μ ≤ κ * F + β * N + γ * μ.real univ := by
  have hm : 0 ≤ μ.real univ := measureReal_nonneg
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hh0) hh]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  calc ∫⁻ x, ENNReal.ofReal (h x) ∂μ
      ≤ ∫⁻ x, (ENNReal.ofReal κ * ENNReal.ofReal (f x) +
          (ENNReal.ofReal β * ENNReal.ofReal (g x) + ENNReal.ofReal γ)) ∂μ := by
        refine lintegral_mono fun x => ?_
        rw [← ENNReal.ofReal_mul hκ, ← ENNReal.ofReal_mul hβ,
          ← ENNReal.ofReal_add (mul_nonneg hβ (hg0 x)) hγ,
          ← ENNReal.ofReal_add (mul_nonneg hκ (hf0 x))
            (add_nonneg (mul_nonneg hβ (hg0 x)) hγ)]
        exact ENNReal.ofReal_le_ofReal ((hle x).trans_eq (by ring))
    _ = ENNReal.ofReal κ * ∫⁻ x, ENNReal.ofReal (f x) ∂μ +
          (ENNReal.ofReal β * ∫⁻ x, ENNReal.ofReal (g x) ∂μ + ENNReal.ofReal γ * μ univ) := by
        have hm1 : Measurable fun x => ENNReal.ofReal β * ENNReal.ofReal (g x) :=
          hg.ennreal_ofReal.const_mul _
        have hm2 : Measurable fun x =>
            ENNReal.ofReal β * ENNReal.ofReal (g x) + ENNReal.ofReal γ :=
          hm1.add measurable_const
        rw [lintegral_add_right _ hm2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left hm1, lintegral_const_mul _ hg.ennreal_ofReal, lintegral_const]
    _ ≤ ENNReal.ofReal κ * ENNReal.ofReal F +
          (ENNReal.ofReal β * ENNReal.ofReal N +
            ENNReal.ofReal γ * ENNReal.ofReal (μ.real univ)) := by
        rw [ofReal_measureReal]
        gcongr
    _ = ENNReal.ofReal (κ * F + β * N + γ * μ.real univ) := by
        rw [← ENNReal.ofReal_mul hκ, ← ENNReal.ofReal_mul hβ, ← ENNReal.ofReal_mul hγ,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

/-- **Local neutrality in expectation.** Let `μ` be a finite measure on the configurations of `n`
electrons and `Y` a fixed list of charges. If the expected field energy of the charges `Y` and the
electrons in the ball `B_R(c)` that contains the support of the cutoff is at most `F`, and the
expected number of electrons in the ball of radius `R + a` is at most `N`, then the expected sum
of the cutoff over the electrons differs from the mass of `μ` times `cutoffCharge Y - (Q_Y -
n)/|Ω| ∫ ψ` by at most `K ((4π)⁻¹ (|B_R| μ(univ) F)^{1/2} + a (μ(univ) chargeCount Y + N))`. The
field energy need not be measurable in the configuration. -/
theorem cutoff_expectation (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) {a : ℝ} (hη : GreenSmear a η.profile) {ρ R K : ℝ}
    (hfit : ChartFits S ρ) (hR : R + a ≤ 2 * ρ) (c : Phys) {ψ : Phys → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hsupp : ∀ v, R < ‖v‖ → ψ v = 0)
    (hK : ∀ u v, |ψ u - ψ v| ≤ K * ‖u - v‖) (Y : List (ℝ × Cell)) {n : ℕ}
    (μ : Measure (Fin n → Cell × Fin 2)) [IsFiniteMeasure μ] {F N : ℝ} (hF0 : 0 ≤ F)
    (hN0 : 0 ≤ N)
    (hF : ∫⁻ x, ENNReal.ofReal (CubePartition.fieldEnergy (closedBall 0 R)
        (smearChart S G η (Y ++ electronCharges x) (toCoord S c))) ∂μ ≤ ENNReal.ofReal F)
    (hN : ∫⁻ x, ENNReal.ofReal (electronCount (torusBall S c (R + a)) x) ∂μ ≤
        ENNReal.ofReal N) :
    |∫ x, ∑ i, ψ (chartPoint S c (x i).1 - c) ∂μ -
        μ.real univ * (cutoffCharge S c ψ Y -
          ((Y.map Prod.fst).sum - n) / S.vol * ∫ v, ψ v)| ≤
      K * ((4 * Real.pi)⁻¹ * Real.sqrt (volume.real (closedBall (0 : Phys) R) *
          μ.real univ * F) + a * (μ.real univ * chargeCount S c (R + a) Y + N)) := by
  have hK0 := cutoffLipschitz_nonneg hK
  have ha := hη.radius_pos
  have hpi : 0 ≤ (4 * Real.pi)⁻¹ := by positivity
  let m : ℝ := μ.real univ
  have hm : 0 ≤ m := measureReal_nonneg
  let V : ℝ := volume.real (closedBall (0 : Phys) R)
  have hV : 0 ≤ V := measureReal_nonneg
  let A : ℝ := cutoffCharge S c ψ Y - ((Y.map Prod.fst).sum - n) / S.vol * ∫ v, ψ v
  let nY : ℝ := chargeCount S c (R + a) Y
  have hnY : 0 ≤ nY := chargeCount_nonneg S c (R + a) Y
  let g : (Fin n → Cell × Fin 2) → ℝ := fun x => ∑ i, ψ (chartPoint S c (x i).1 - c)
  let Fx : (Fin n → Cell × Fin 2) → ℝ := fun x =>
    CubePartition.fieldEnergy (closedBall 0 R) (smearChart S G η (Y ++ electronCharges x) (toCoord S c))
  let Nx : (Fin n → Cell × Fin 2) → ℝ := fun x => electronCount (torusBall S c (R + a)) x
  have hFx0 (x : Fin n → Cell × Fin 2) : 0 ≤ Fx x := integral_nonneg fun _ => sq_nonneg _
  have hNx0 (x : Fin n → Cell × Fin 2) : 0 ≤ Nx x := electronCount_nonneg _ x
  have hNm : Measurable Nx := measurable_electronCount (measurableSet_radialCoreBall S c (R + a))
  -- Gauss' law at each configuration
  have hpoint (x : Fin n → Cell × Fin 2) :
      |g x - A| ≤ K * ((4 * Real.pi)⁻¹ * Real.sqrt (V * Fx x) + a * (nY + Nx x)) := by
    have h := cutoffCharge_gauss_ball S hG η hη hfit hR (Y ++ electronCharges x) c hψ hsupp hK
    rw [cutoffCharge_append, cutoffCharge_electronCharges, chargeCount_append,
      chargeCount_electronCharges, List.map_append, List.sum_append, electronCharges_sum] at h
    have e : g x - A = -(cutoffCharge S c ψ Y + -∑ i, ψ (chartPoint S c (x i).1 - c) -
        ((Y.map Prod.fst).sum + -(n : ℝ)) / S.vol * ∫ v, ψ v) := by
      simp only [g, A]
      ring
    rw [e, abs_neg]
    exact h
  -- the sum of the cutoff is bounded and measurable
  have hgm : Measurable g := Finset.measurable_sum _ fun i _ =>
    hψ.continuous.measurable.comp
      (((measurable_chartPoint S c).comp (measurable_fst.comp (measurable_pi_apply i))).sub_const c)
  obtain ⟨Bψ, hBψ⟩ := (cutoffSupport_compact hsupp).exists_bound_of_continuous hψ.continuous
  have hgi : Integrable g μ := by
    refine Integrable.of_bound hgm.aestronglyMeasurable (n * Bψ) (ae_of_all _ fun x => ?_)
    calc ‖g x‖ ≤ ∑ i : Fin n, ‖ψ (chartPoint S c (x i).1 - c)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, Bψ := Finset.sum_le_sum fun i _ => hBψ _
      _ = n * Bψ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hstep : |∫ x, g x ∂μ - m * A| ≤ ∫ x, |g x - A| ∂μ := by
    have e : ∫ x, g x ∂μ - m * A = ∫ x, (g x - A) ∂μ := by
      rw [integral_sub hgi (integrable_const A), integral_const, smul_eq_mul]
    rw [e]
    exact abs_integral_le_integral_abs
  have hmeas : AEStronglyMeasurable (fun x => |g x - A|) μ :=
    (hgm.sub_const A).abs.aestronglyMeasurable
  have amgm (t : ℝ) (ht : 0 < t) (y : ℝ) (hy : 0 ≤ y) :
      Real.sqrt (V * y) ≤ (t * V + y / t) / 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have e : ((t * V + y / t) / 2) ^ 2 - V * y = ((t * V - y / t) / 2) ^ 2 := by
      field_simp
      ring
    nlinarith [sq_nonneg ((t * V - y / t) / 2)]
  have key (t : ℝ) (ht : 0 < t) : ∫ x, |g x - A| ∂μ ≤
      K * (4 * Real.pi)⁻¹ * ((F / t + t * (V * m)) / 2) + K * a * (m * nY + N) := by
    have hle (x : Fin n → Cell × Fin 2) : |g x - A| ≤
        K * (4 * Real.pi)⁻¹ / (2 * t) * Fx x + K * a * Nx x +
          (K * (4 * Real.pi)⁻¹ * (t * V) / 2 + K * a * nY) := by
      have h3 : K * ((4 * Real.pi)⁻¹ * Real.sqrt (V * Fx x) + a * (nY + Nx x)) ≤
          K * ((4 * Real.pi)⁻¹ * ((t * V + Fx x / t) / 2) + a * (nY + Nx x)) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left (amgm t ht (Fx x) (hFx0 x)) hpi) le_rfl) hK0
      refine ((hpoint x).trans h3).trans_eq ?_
      field_simp
      ring
    have h := integral_le_of_two_bounds μ hmeas (fun x => abs_nonneg _) hFx0 hNx0 hNm
      (κ := K * (4 * Real.pi)⁻¹ / (2 * t)) (β := K * a)
      (γ := K * (4 * Real.pi)⁻¹ * (t * V) / 2 + K * a * nY)
      (by positivity) (by positivity) (by positivity) hF0 hN0 hle hF hN
    refine h.trans_eq ?_
    change K * (4 * Real.pi)⁻¹ / (2 * t) * F + K * a * N +
      (K * (4 * Real.pi)⁻¹ * (t * V) / 2 + K * a * nY) * m = _
    field_simp
    ring
  have hopt := le_sqrt_of_forall_pos (x := ∫ x, |g x - A| ∂μ) (κ := K * (4 * Real.pi)⁻¹)
    (d := K * a * (m * nY + N)) (P := V * m) (Q := F) (by positivity) (by positivity) hF0 key
  calc |∫ x, g x ∂μ - m * A| ≤ ∫ x, |g x - A| ∂μ := hstep
    _ ≤ K * (4 * Real.pi)⁻¹ * Real.sqrt (V * m * F) + K * a * (m * nY + N) := hopt
    _ = K * ((4 * Real.pi)⁻¹ * Real.sqrt (V * m * F) + a * (m * nY + N)) := by ring

/-- The field energy of a list of charges on closed balls about a fixed centre is monotone in the
radius. -/
theorem smearChart_fieldEnergy_mono (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) (X : List (ℝ × Cell)) (p : Fin 3 → ℝ) (c : Phys) {r R : ℝ}
    (hrR : r ≤ R) :
    CubePartition.fieldEnergy (closedBall c r) (smearChart S G η X p) ≤
      CubePartition.fieldEnergy (closedBall c R) (smearChart S G η X p) := by
  have hg : Continuous (gradient (smearChart S G η X p)) :=
    CoulombSystems.LocalH1.continuous_gradient (smearChart_contDiff S hG η X p)
  exact setIntegral_mono_set
    ((hg.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall c R))
    (ae_of_all _ fun v => sq_nonneg _)
    (ae_of_all _ fun _ hv => closedBall_subset_closedBall hrR hv)

end Transport

end ThermalCrystals.Ground
