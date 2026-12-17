import ThermalCrystals.Ground.TwoHoleLiftBase

/-! Estimate the smeared column using the moment of the weighted column.
The bound is independent of the operator norm of the weight on the cell. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ENNReal

namespace ThermalCrystals.Ground

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {K : X → ℝ}
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

theorem norm_smear_le (hK : MemLp K 2 μ) {F : X → H} (hF : MemLp F 2 μ) {C : ℝ}
    (hC : 0 ≤ C) (cap : (∫⁻ x, ‖F x‖ₑ ^ 2 ∂μ) ≤ ENNReal.ofReal C) :
    ‖∫ x, K x • F x ∂μ‖ ≤ Real.sqrt C * Real.sqrt (∫ x, ‖K x‖ ^ 2 ∂μ) := by
  have hK' : MemLp (fun x => ‖K x‖) (ENNReal.ofReal 2) μ := by simpa using hK.norm
  have hF' : MemLp (fun x => ‖F x‖) (ENNReal.ofReal 2) μ := by simpa using hF.norm
  have cs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun x => norm_nonneg (K x))
    (Eventually.of_forall fun x => norm_nonneg (F x)) hK' hF'
  have mass : (∫ x, ‖F x‖ ^ 2 ∂μ) ≤ C := by
    have hi := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top cap
    rw [ENNReal.toReal_ofReal hC] at ht
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) hi.1]
    simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    exact ht
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_smul]
  rw [mul_comm (Real.sqrt C)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt mass) (Real.sqrt_nonneg _))
  simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using cs

variable [NormedSpace ℂ H] [IsScalarTower ℝ ℂ H]

theorem norm_map_smear_le (T : H →L[ℂ] H) (hK : MemLp K 2 μ)
    {F : X → H} (hF : MemLp F 2 μ) {C : ℝ} (hC : 0 ≤ C)
    (cap : (∫⁻ x, ‖T (F x)‖ₑ ^ 2 ∂μ) ≤ ENNReal.ofReal C) :
    ‖T (∫ x, K x • F x ∂μ)‖ ≤ Real.sqrt C * Real.sqrt (∫ x, ‖K x‖ ^ 2 ∂μ) := by
  have hi : Integrable (fun x => K x • F x) μ :=
    memLp_one_iff_integrable.mp (hK.smul hF)
  have transfer : T (∫ x, K x • F x ∂μ) = ∫ x, K x • T (F x) ∂μ := by
    rw [← T.integral_comp_comm hi]
    exact integral_congr_ae (Eventually.of_forall fun x => T.map_smul_of_tower (K x) (F x))
  rw [transfer]
  exact norm_smear_le hK (T.comp_memLp' hF) hC cap

/-- Both weights are applied to the same inner masked column. -/
theorem norm_sum_map_smear_le (A S M : H →L[ℂ] H) (hK : MemLp K 2 μ)
    {F : X → H} (hF : MemLp F 2 μ) {C : ℝ} (hC : 0 ≤ C)
    (count : (∫⁻ x, ‖S (A (F x))‖ₑ ^ 2 ∂μ) ≤ ENNReal.ofReal C)
    (field : (∫⁻ x, ‖M (A (F x))‖ₑ ^ 2 ∂μ) ≤ ENNReal.ofReal C) :
    ‖(S + M) (A (∫ x, K x • F x ∂μ))‖ ≤
      2 * Real.sqrt C * Real.sqrt (∫ x, ‖K x‖ ^ 2 ∂μ) := by
  rw [ContinuousLinearMap.add_apply, mul_assoc, two_mul]
  exact (norm_add_le _ _).trans (add_le_add
    (norm_map_smear_le (S.comp A) hK hF hC count)
    (norm_map_smear_le (M.comp A) hK hF hC field))

end ThermalCrystals.Ground
