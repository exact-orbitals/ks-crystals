import Common.Analysis.Defs

/-! # Shared analysis lemmas: Cutoff

Declarations used by more than one library. Their names keep the namespace in which
they were first stated. -/

open Filter Set Topology
open scoped ContDiff

noncomputable section

namespace CoulombSystems

open RealAnalysis.C2WeakGradient

private def unitBump : ContDiffBump (0 : R3) :=
  { rIn := 1, rOut := 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }

private def radialBump (x : R3) : ℝ :=
  (ContDiffBumpBase.ofInnerProductSpace R3).toFun
    (unitBump.rOut / unitBump.rIn) (unitBump.rIn⁻¹ • x)

/-- The scaled smooth radial cutoff `χ_R(x) = χ(R⁻¹ • x)`. -/
def chiR (R : ℝ) : R3 → ℝ := fun x => radialBump (R⁻¹ • x)

private theorem radialBump_eq_smoothTransition (x : R3) :
    radialBump x = Real.smoothTransition (2 - ‖x‖) := by
  simp [radialBump, unitBump, ContDiffBumpBase.ofInnerProductSpace]
  norm_num

private theorem radialBump_contDiff : ContDiff ℝ ∞ radialBump := by
  rw [contDiff_iff_contDiffAt]
  intro x
  let b := ContDiffBumpBase.ofInnerProductSpace R3
  have hmem : ((2 : ℝ), x) ∈ Ioi (1 : ℝ) ×ˢ (univ : Set R3) := ⟨by norm_num, mem_univ _⟩
  have h := (b.smooth _ hmem).contDiffAt
    (prod_mem_nhds (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2)) univ_mem)
  have hc := h.comp x (contDiff_const.prodMk contDiff_id).contDiffAt
  have heq : radialBump = fun y => b.toFun 2 y := by
    funext y
    simp [radialBump, unitBump, b]
  rw [heq]
  exact hc

private theorem radialBump_hasCompactSupport : HasCompactSupport radialBump := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) 2)
  intro x hx
  simp only [Function.mem_support] at hx
  by_contra h
  have hx' : 2 < ‖x‖ := by
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using h
  apply hx
  rw [radialBump_eq_smoothTransition]
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem radialBump_anti {x y : R3} (h : ‖y‖ ≤ ‖x‖) : radialBump x ≤ radialBump y := by
  rw [radialBump_eq_smoothTransition, radialBump_eq_smoothTransition]
  exact Real.smoothTransition.monotone (sub_le_sub_left h 2)

/-- Every positive-radius cutoff is smooth. -/
theorem chiR_contDiff {R : ℝ} (_hR : 0 < R) : ContDiff ℝ ∞ (chiR R) := by
  exact radialBump_contDiff.comp (contDiff_id.const_smul R⁻¹)

/-- Every positive-radius cutoff has compact support. -/
theorem chiR_hasCompactSupport {R : ℝ} (hR : 0 < R) : HasCompactSupport (chiR R) := by
  exact radialBump_hasCompactSupport.comp_smul (inv_ne_zero hR.ne')

/-- The cutoffs are nonnegative. -/
theorem chiR_nonneg (R : ℝ) (x : R3) : 0 ≤ chiR R x := by
  rw [chiR, radialBump_eq_smoothTransition]
  exact Real.smoothTransition.nonneg _

/-- The cutoffs are at most one. -/
theorem chiR_le_one (R : ℝ) (x : R3) : chiR R x ≤ 1 := by
  rw [chiR, radialBump_eq_smoothTransition]
  exact Real.smoothTransition.le_one _

/-- `χ_R` equals one on the closed ball of radius `R`. -/
theorem chiR_eq_one {R : ℝ} (hR : 0 < R) {x : R3} (hx : ‖x‖ ≤ R) : chiR R x = 1 := by
  rw [chiR, radialBump_eq_smoothTransition]
  apply Real.smoothTransition.one_of_one_le
  simp only [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR]
  rw [inv_mul_eq_div]
  have hdiv : ‖x‖ / R ≤ 1 := (div_le_one hR).mpr hx
  linarith

/-- `χ_R` vanishes outside the open ball of radius `2R`. -/
theorem chiR_eq_zero {R : ℝ} (hR : 0 < R) {x : R3} (hx : 2 * R ≤ ‖x‖) : chiR R x = 0 := by
  rw [chiR, radialBump_eq_smoothTransition]
  apply Real.smoothTransition.zero_of_nonpos
  simp only [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR]
  rw [inv_mul_eq_div]
  have hdiv : 2 ≤ ‖x‖ / R := (le_div_iff₀ hR).mpr (by simpa [mul_comm] using hx)
  linarith

/-- The gradient of the scaled family has a uniform `C / R` bound for `R ≥ 1`. -/
theorem chiR_gradient_bound :
    ∃ C : ℝ, ∀ R ≥ 1, ∀ x : R3, ‖gradient (chiR R) x‖ ≤ C / R := by
  obtain ⟨C, hC⟩ :=
    (radialBump_contDiff.continuous_fderiv (by simp)).bounded_above_of_compact_support
      (radialBump_hasCompactSupport.fderiv ℝ)
  refine ⟨C, fun R hR x => ?_⟩
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  change ‖(InnerProductSpace.toDual ℝ R3).symm (fderiv ℝ (chiR R) x)‖ ≤ C / R
  rw [show fderiv ℝ (chiR R) x = R⁻¹ • fderiv ℝ radialBump (R⁻¹ • x) by
    exact fderiv_comp_smul R⁻¹]
  simp only [map_smul, norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs,
    abs_inv, abs_of_pos hR0]
  calc
    R⁻¹ * ‖fderiv ℝ radialBump (R⁻¹ • x)‖ ≤ R⁻¹ * C :=
      mul_le_mul_of_nonneg_left (hC _) (inv_nonneg.mpr hR0.le)
    _ = C / R := by rw [div_eq_inv_mul, mul_comm]

/-- The family is increasing in its radius. -/
theorem chiR_mono {R R' : ℝ} (hR : 0 < R) (hRR' : R ≤ R') (x : R3) :
    chiR R x ≤ chiR R' x := by
  apply radialBump_anti
  have hR' : 0 < R' := hR.trans_le hRR'
  simp only [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR, abs_of_pos hR']
  exact mul_le_mul_of_nonneg_right (inv_le_inv₀ hR' hR |>.mpr hRR') (norm_nonneg x)

end CoulombSystems
