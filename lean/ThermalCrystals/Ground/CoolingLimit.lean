module

public import ThermalCrystals.Ground.CoolingExtraction
public import ThermalCrystals.Ground.FibreRepresentatives
public import ThermalCrystals.Ground.FieldEnergy
public import ThermalCrystals.Ground.ThermalOccupation

/-!
# Passage to a ground occupation

Let `vⱼ` represent a fixed positive density `n` at inverse temperatures `βⱼ → ∞`, and suppose
that the potentials obey the uniform bound `CoolingBound`. Along a subsequence `vⱼ`
converges weakly in `L²` to a potential `w`, and the thermal occupations converge to a field of
density matrices `γ(κ)` with density `n` (`cooling_limit`).

In almost every fibre `γ(κ)` minimizes the energy in the potential `w`. The comparison is with the
occupation `σ` that is two on the negative bands of `w` and zero on the others. Up to `C / βⱼ` the
thermal energies are at most the energies of `σ`, which converge fibre by fibre; the energies of
`γ(κ)` are the limit of the thermal energies after integration over the zone. By
`DensityMatrix.ground_filling`, `γ(κ)` is two on the negative bands and zero on the positive bands.
-/

open MeasureTheory Filter Set Topology InnerProductSpace
open scoped ENNReal InnerProductSpace

@[expose] public noncomputable section
namespace ThermalCrystals.Ground
open Uniqueness PrescribedDensity ForwardRegularity

local notation "Z" => Fin 3 → ℤ
local notation "K" => Fin 3 → ℝ

/-- If functions `fⱼ` with a common upper bound are asymptotically at most `e`, and their integrals
converge to the integral of `e`, then almost everywhere `fⱼ` returns to every neighbourhood
of `e`. -/
private theorem ae_frequently_of_integral {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsFiniteMeasure ν] {f : ℕ → X → ℝ} {e : X → ℝ} (hf : ∀ j, Integrable (f j) ν)
    (he : Integrable e ν) {C : ℝ} (hC : ∀ j, ∀ᵐ x ∂ν, f j x ≤ C)
    (hint : Tendsto (fun j => ∫ x, f j x ∂ν) atTop (𝓝 (∫ x, e x ∂ν)))
    (hle : ∀ᵐ x ∂ν, ∀ ε > 0, ∀ᶠ j in atTop, f j x ≤ e x + ε) :
    ∀ᵐ x ∂ν, ∀ ε > 0, ∃ᶠ j in atTop, e x - ε ≤ f j x := by
  have hd (j : ℕ) : Integrable (fun x => f j x - e x) ν := (hf j).sub he
  have hpos : Tendsto (fun j => ∫ x, max (f j x - e x) 0 ∂ν) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := ν)
      (F := fun j x => max (f j x - e x) 0) (f := fun _ => 0) (fun x => |C| + |e x|)
      (fun j => (hd j).pos_part.aestronglyMeasurable) ((integrable_const _).add he.abs)
      (fun j => (hC j).mono fun x hx => ?_) (hle.mono fun x hx => ?_)
    · simpa using h
    · rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [le_abs_self C, neg_abs_le (e x)]) (by positivity)
    · refine tendsto_order.mpr ⟨fun a ha => .of_forall fun j => ha.trans_le (le_max_right _ _),
        fun a ha => (hx (a / 2) (half_pos ha)).mono fun j hj => max_lt (by linarith) ha⟩
  have habs : Tendsto (fun j => ∫ x, ‖f j x - e x‖ ∂ν) atTop (𝓝 0) := by
    have h := (hpos.const_mul 2).sub (hint.sub_const (∫ x, e x ∂ν))
    rw [mul_zero, sub_self, sub_zero] at h
    refine h.congr fun j => ?_
    rw [← integral_sub (hf j) he, ← integral_const_mul, ← integral_sub
      ((hd j).pos_part.const_mul 2) (hd j)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [Real.norm_eq_abs]
    rcases le_total (f j x - e x) 0 with h | h
    · rw [max_eq_right h, abs_of_nonpos h]; ring
    · rw [max_eq_left h, abs_of_nonneg h]; ring
  have hm : TendstoInMeasure ν f atTop e := by
    refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ?_
    have h := ENNReal.tendsto_ofReal habs
    rw [ENNReal.ofReal_zero] at h
    refine h.congr fun j => ?_
    rw [ofReal_integral_norm_eq_lintegral_eNorm (hd j),
      eLpNorm_one_eq_lintegral_eNorm
        (show AEStronglyMeasurable (f j - e) ν from (hd j).aestronglyMeasurable)]
    rfl
  obtain ⟨ns, hns, h⟩ := hm.exists_seq_tendsto_ae
  filter_upwards [h] with x hx ε hε
  exact hns.tendsto_atTop.frequently
    ((hx.eventually (lt_mem_nhds (show e x - ε < e x by linarith))).mono
      fun i hi => hi.le).frequently

/-- The occupation that is two on the negative bands and zero on the others has finite kinetic
energy and a square-integrable density. -/
private theorem exists_filled_bands (L : Lattice) {w : Cell → ℝ} (hw : MemLp w 2 μcell) {κ : K}
    (hκ : κ ∈ BZ) (F : Eigenbasis L w κ) : ∃ σ : DensityMatrix, σ.φ = F.φ ∧
      (∀ i, σ.n i = if F.ε i < 0 then 2 else 0) ∧ σ.FiniteKinetic L κ ∧
      MemLp σ.density 2 μcell := by
  have hfin : {i | F.ε i < 0}.Finite :=
    (finite_energy_le L hw hκ F 0).subset fun i (hi : F.ε i < 0) => show F.ε i ≤ 0 from hi.le
  let S := hfin.toFinset
  have hS (i : ℕ) (hi : i ∉ S) : (if F.ε i < 0 then (2 : ℝ) else 0) = 0 :=
    ite_eq_right (by simpa [S] using hi)
  let σ : DensityMatrix :=
    { φ := F.φ
      n := fun i => if F.ε i < 0 then 2 else 0
      memL2 := F.memL2
      orthonormal := F.orthonormal
      occ_nonneg := fun i => by split_ifs <;> norm_num
      occ_le_two := fun i => by split_ifs <;> norm_num
      trace_summable := summable_of_ne_finset_zero hS }
  refine ⟨σ, rfl, fun _ => rfl, ?_, ?_⟩
  · rw [DensityMatrix.FiniteKinetic, σ.kineticENN_eq L κ fun i _ => (F.eigen i).1.1,
      tsum_eq_sum (s := S) fun i hi => by simp [σ, hS i hi]]
    exact ENNReal.sum_lt_top.mpr fun i _ => ENNReal.ofReal_lt_top
  · have hd : σ.density = fun x => ∑ i ∈ S, σ.n i * ‖F.φ i x‖ ^ 2 := by
      funext x
      have h0 (i : ℕ) : 0 ≤ σ.n i * ‖F.φ i x‖ ^ 2 := mul_nonneg (σ.occ_nonneg i) (sq_nonneg _)
      rw [DensityMatrix.density, DensityMatrix.densityENN,
        tsum_eq_sum (s := S) fun i hi => by simp [σ, hS i hi],
        ENNReal.toReal_sum fun i _ => ENNReal.ofReal_ne_top]
      exact Finset.sum_congr rfl fun i _ => ENNReal.toReal_ofReal (h0 i)
    obtain ⟨B, -, hB⟩ := weak_eigen_ball_bound L (lpNorm_nonneg (f := w) (p := 2) (μ := μcell))
    rw [hd]
    refine memLp_finsetSum _ fun i _ => MemLp.const_mul ?_ _
    refine (MemLp.of_bound (p := ∞) ((F.memL2 i).aestronglyMeasurable.norm.pow 2)
      ((B * (1 + |F.ε i|) * ‖cellToLp (F.eigen i).1.1.1‖) ^ 2) ?_).mono_exponent le_top
    filter_upwards [hB hw le_rfl ⟨κ, hκ⟩ (F.eigen i)] with x hx
    exact (Real.norm_of_nonneg (sq_nonneg ‖F.φ i x‖)).trans_le
      (pow_le_pow_left₀ (norm_nonneg _) hx 2)

/-- In one fibre the thermal energies are asymptotically at most the energy of the occupation that
is two on the negative bands of the limit potential. -/
private theorem thermal_comparison (L : Lattice) {W : ℝ} (hW : 0 ≤ W) {β : ℕ → ℝ}
    (hβ : ∀ j, 1 ≤ β j) (hβt : Tendsto β atTop atTop) {v : ℕ → Cell → ℝ}
    (hv : ∀ j, MemLp (v j) 2 μcell) (hvW : ∀ j, lpNorm (v j) 2 μcell ≤ W) {w : Cell → ℝ}
    (hw : MemLp w 2 μcell) (weak : ∀ f : Cell → ℝ, MemLp f 2 μcell →
      Tendsto (fun j => ∫ x, v j x * f x ∂μcell) atTop (𝓝 (∫ x, w x * f x ∂μcell)))
    {κ : K} (hκ : κ ∈ BZ) (E : ∀ j, Eigenbasis L (v j) κ)
    (hs : ∀ j, Summable fun i => fd (β j) 0 ((E j).ε i)) (F : Eigenbasis L w κ) :
    ∃ σ : DensityMatrix, σ.φ = F.φ ∧ GroundRule F.ε 0 σ.n ∧ σ.FiniteKinetic L κ ∧
      ∀ ε > 0, ∀ᶠ j in atTop, (SpectralLimit.fdMatrix (β j) 0 (E j) (hs j)).grandEnergy L (v j) κ 0 ≤
        σ.grandEnergy L w κ 0 + ε := by
  obtain ⟨σ, hσ, hn, hK, hd⟩ := exists_filled_bands L hw hκ F
  obtain ⟨C, hC⟩ := thermal_energy_le L hW
  refine ⟨σ, hσ, fun i => ⟨fun h => (hn i).trans (ite_eq_left h),
    fun h => (hn i).trans (ite_eq_right h.not_gt)⟩, hK, fun ε hε => ?_⟩
  have lim : Tendsto (fun j => σ.grandEnergy L (v j) κ 0 + C / β j) atTop
      (𝓝 (σ.grandEnergy L w κ 0 + 0)) :=
    (((weak _ hd).const_add _).sub_const _).add (hβt.const_div_atTop C)
  filter_upwards [lim.eventually_le_const (add_lt_add_right hε _)] with j hj
  exact (hC (hβ j) (hv j) (hvW j) κ hκ (E j) (hs j) F σ hσ (fun i => by
    rw [hn]; split_ifs <;> simp) hK).trans hj

/-- **Passage to a ground occupation.** Under the uniform bound for the potentials that
represent `n`, there are a potential `w` and a measurable field of density matrices `γ(κ)` with a
common bound for `Tr (Sκ γ(κ) Sκ)` and with density `n`, such that in almost every fibre
`γ(κ)` is two on the negative bands of `w` and zero on the positive bands. -/
theorem cooling_limit (A : Lattice) {n g : Cell → ℝ} (hn : Continuous n)
    {m : ℝ} (hm : 0 < m) (floor : ∀ x, m ≤ n x) (lap : IsLaplacian A n g)
    (hg : MemLp g 2 μcell) (bound : CoolingBound A n g) :
    ∃ (w : Cell → ℝ) (γ : K → DensityMatrix) (C : ℝ), MemLp w 2 μcell ∧
      MemLp (fun x => w x - g x / (4 * n x)) 3 μcell ∧
      (∀ a b, AEStronglyMeasurable (occupationField γ a b) zoneMeasure) ∧
      (∀ᵐ κ ∂zoneMeasure, Summable (fun a => symbol A κ a ^ 2 * (γ κ).modeOccupation a) ∧
        (∑' a, symbol A κ a ^ 2 * (γ κ).modeOccupation a) ≤ C) ∧
      (∀ u : Cell → ℝ, MemLp u 2 μcell →
        ∫ κ, (∫ x, u x * (γ κ).density x ∂μcell) ∂zoneMeasure = A.vol * ∫ x, u x * n x ∂μcell) ∧
      ∀ᵐ κ ∂zoneMeasure, ∀ (F : Eigenbasis A w κ) (i : ℕ),
        (F.ε i < 0 → (γ κ).operator (hilbertBasis F i) = (2 : ℂ) • hilbertBasis F i) ∧
        (0 < F.ε i → (γ κ).operator (hilbertBasis F i) = 0) := by
  obtain ⟨β, v, B, w, W, hβ, hβt, hvW, hw, hwr, weak⟩ :=
    cooling_potential_limit A hn hm floor lap hg bound
  have hβ0 (j : ℕ) : 0 < β j := one_pos.trans_le (hβ j)
  have hv (j : ℕ) : MemLp (v j) 2 μcell := Lp.memLp _
  have hW : 0 ≤ max W 0 := le_max_right _ _
  have hvW' (j : ℕ) : lpNorm (v j) 2 μcell ≤ max W 0 := by
    rw [← toReal_eLpNorm, ← ENNReal.toReal_ofReal']
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hvW j)
  have hn2 : MemLp n 2 μcell := hn.memLp_of_hasCompactSupport (.of_compactSpace n)
  obtain ⟨C, hC⟩ := thermal_moment A hW
  -- the limit of the thermal occupations
  let γ : ℕ → K → DensityMatrix := fun j => thermalOccupation (B j) (hβ0 j) (hv j)
  have hmeas (j : ℕ) (a b : Z) : AEStronglyMeasurable (occupationField (γ j) a b) zoneMeasure :=
    thermalOccupation_entry_measurable (B j) (hβ0 j) (hv j) a b
  have hmom (j : ℕ) : ∀ᵐ κ ∂zoneMeasure,
      Summable (fun a => symbol A κ a ^ 2 * (γ j κ).modeOccupation a) ∧
      (∑' a, symbol A κ a ^ 2 * (γ j κ).modeOccupation a) ≤ C := by
    filter_upwards [zone_ae_mem_BZ] with κ hκ
    simp only [γ, thermalOccupation_of_mem _ _ _ hκ]
    exact (hC (hβ j) (hv j) (hvW' j) κ hκ _ _).2
  obtain ⟨φ, hφ, D, hDm, hDC, lim⟩ := occupation_limit A γ hmeas hmom
  -- the density
  have hγ (j : ℕ) {u : Cell → ℝ} (hu : MemLp u 2 μcell) :
      ∫ κ, (γ j κ).grandEnergy A u κ 0 ∂zoneMeasure =
        (∫ κ, (γ j κ).grandEnergy A 0 κ 0 ∂zoneMeasure) + A.vol * ∫ x, u x * n x ∂μcell := by
    rw [(integral_potential A (hmeas j) (hmom j) hu).2]
    exact congrArg _ (thermal_potential (B j) (hβ0 j) (hv j) hu.aestronglyMeasurable
      (hu.integrable_mul hn2)).2
  have hD {u : Cell → ℝ} (hu : MemLp u 2 μcell) :
      ∫ κ, (∫ x, u x * (D κ).density x ∂μcell) ∂zoneMeasure = A.vol * ∫ x, u x * n x ∂μcell := by
    have h := (lim u hu).sub (lim 0 MemLp.zero)
    simp only [hγ _ hu, (integral_potential A hDm hDC hu).2, add_sub_cancel_left] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  -- the energies
  have hint : Tendsto (fun j => ∫ κ, (γ (φ j) κ).grandEnergy A (v (φ j)) κ 0 ∂zoneMeasure) atTop
      (𝓝 (∫ κ, (D κ).grandEnergy A w κ 0 ∂zoneMeasure)) := by
    simp only [hγ _ (hv _), (integral_potential A hDm hDC hw).2, hD hw]
    exact (lim 0 MemLp.zero).add (((weak n hn2).comp hφ.tendsto_atTop).const_mul _)
  have hup (j : ℕ) : ∀ᵐ κ ∂zoneMeasure, (γ (φ j) κ).grandEnergy A (v (φ j)) κ 0 ≤ C := by
    filter_upwards [zone_ae_mem_BZ] with κ hκ
    simp only [γ, thermalOccupation_of_mem _ _ _ hκ]
    refine (hasSum_le (fun i => ?_) (thermal_grandEnergy (hβ0 (φ j)) (hv _) hκ _ _)
      (fd_polynomial_moment (hβ0 (φ j)) 0 (hv _) hκ _ 2).hasSum).trans
        (hC (hβ (φ j)) (hv _) (hvW' _) κ hκ _
          (finite_fibre_kinetic (hβ0 (φ j)) (hv _) hκ ((B (φ j)).E κ)).choose).1
    refine mul_le_mul_of_nonneg_left ?_ (fd_pos _ _ _).le
    nlinarith [le_abs_self (((B (φ j)).E κ).ε i), abs_nonneg (((B (φ j)).E κ).ε i)]
  have cmp {κ : K} (hκ : κ ∈ BZ) (F : Eigenbasis A w κ) :
      ∃ σ : DensityMatrix, σ.φ = F.φ ∧ GroundRule F.ε 0 σ.n ∧ σ.FiniteKinetic A κ ∧
        ∀ ε > 0, ∀ᶠ j in atTop, (γ (φ j) κ).grandEnergy A (v (φ j)) κ 0 ≤
          σ.grandEnergy A w κ 0 + ε := by
    simp only [γ, thermalOccupation_of_mem _ _ _ hκ]
    exact thermal_comparison A hW (fun j => hβ (φ j)) (hβt.comp hφ.tendsto_atTop)
      (fun j => hv (φ j)) (fun j => hvW' (φ j)) hw
      (fun f hf => (weak f hf).comp hφ.tendsto_atTop) hκ _ _ F
  have hB := zoneFormBound_of_memLp_two A hw
  have hw2 : MemLp w (ENNReal.ofReal 2) μcell := by simpa using hw
  have freq := ae_frequently_of_integral
    (fun j => (integral_grandEnergy A (hmeas (φ j)) (hmom (φ j)) (hv (φ j))).1)
    (integral_grandEnergy A hDm hDC hw).1 hup hint (by
      filter_upwards [hDC, zone_ae_mem_BZ] with κ h hκ ε hε
      obtain ⟨F⟩ := SpectralLimit.exists_eigenbasis_of_memLp A (p := 2) (by norm_num) hw2 κ
      obtain ⟨σ, hσ, rule, hK, hle⟩ := cmp hκ F
      have h0 := (DensityMatrix.ground_filling hB hκ F hσ rule hK
        (finiteKinetic_of_moment (D κ) h.1)).1
      exact (hle ε hε).mono fun j hj => hj.trans (add_le_add_left h0 ε))
  refine ⟨w, D, C, hw, hwr, hDm, hDC, fun u hu => hD hu, ?_⟩
  filter_upwards [freq, hDC, zone_ae_mem_BZ] with κ hfr h hκ F
  obtain ⟨σ, hσ, rule, hK, hle⟩ := cmp hκ F
  refine (DensityMatrix.ground_filling hB hκ F hσ rule hK
    (finiteKinetic_of_moment (D κ) h.1)).2 (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨j, h1, h2⟩ := ((hfr (ε / 2) (half_pos hε)).and_eventually
    (hle (ε / 2) (half_pos hε))).exists
  linarith

end ThermalCrystals.Ground
