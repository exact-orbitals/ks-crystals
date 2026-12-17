import ThermalCrystals.OperatorLayerDefs

open MeasureTheory Filter Set Topology Complex InnerProductSpace
open scoped ENNReal InnerProductSpace
noncomputable section
namespace ThermalCrystals.DensityMatrix

lemma orbital_integrable_norm_sq (γ : DensityMatrix) (i : ℕ) :
    Integrable (fun x => ‖γ.φ i x‖ ^ 2) μcell :=
  (memLp_two_iff_integrable_sq_norm (γ.memL2 i).aestronglyMeasurable).1 (γ.memL2 i)

lemma orbital_integral_norm_sq (γ : DensityMatrix) (i : ℕ) :
    (∫ x, ‖γ.φ i x‖ ^ 2 ∂μcell) = 1 := by
  have hp : (fun x => starRingEnd ℂ (γ.φ i x) * γ.φ i x) =
      fun x => ((‖γ.φ i x‖ ^ 2 : ℝ) : ℂ) := by
    funext x
    rw [Complex.conj_mul']
    norm_cast
  have he := γ.orthonormal i i
  rw [inner2, hp] at he
  rw [integral_complex_ofReal] at he
  simpa using congrArg Complex.re he

lemma densityENN_aemeasurable (γ : DensityMatrix) : AEMeasurable γ.densityENN μcell := by
  apply AEMeasurable.tsum
  intro i
  exact (((γ.memL2 i).aestronglyMeasurable.norm.pow 2).const_mul (γ.n i)).aemeasurable.ennreal_ofReal

/-- The density has exactly the trace as total mass, before taking real representatives. -/
theorem lintegral_densityENN (γ : DensityMatrix) :
    (∫⁻ x, γ.densityENN x ∂μcell) = ENNReal.ofReal γ.trace := by
  change (∫⁻ x, ∑' i, ENNReal.ofReal (γ.n i * ‖γ.φ i x‖ ^ 2) ∂μcell) = _
  rw [lintegral_tsum]
  · have he (i : ℕ) : (∫⁻ x, ENNReal.ofReal (γ.n i * ‖γ.φ i x‖ ^ 2) ∂μcell) =
        ENNReal.ofReal (γ.n i) := by
      rw [← ofReal_integral_eq_lintegral_ofReal ((γ.orbital_integrable_norm_sq i).const_mul _)
        (Eventually.of_forall fun x => mul_nonneg (γ.occ_nonneg i) (sq_nonneg _)),
        integral_const_mul, γ.orbital_integral_norm_sq, mul_one]
    simp_rw [he]
    exact (ENNReal.ofReal_tsum_of_nonneg γ.occ_nonneg γ.trace_summable).symm
  · intro i
    exact (((γ.memL2 i).aestronglyMeasurable.norm.pow 2).const_mul (γ.n i)).aemeasurable.ennreal_ofReal

theorem densityENN_lt_top_ae (γ : DensityMatrix) : ∀ᵐ x ∂μcell, γ.densityENN x < ⊤ :=
  ae_lt_top' γ.densityENN_aemeasurable (by rw [γ.lintegral_densityENN]; exact ENNReal.ofReal_ne_top)

theorem density_integrable (γ : DensityMatrix) : Integrable γ.density μcell :=
  integrable_toReal_of_lintegral_ne_top γ.densityENN_aemeasurable
    (by rw [γ.lintegral_densityENN]; exact ENNReal.ofReal_ne_top)

/-- The real density is integrable and has the physical particle number. -/
theorem integral_density (γ : DensityMatrix) : (∫ x, γ.density x ∂μcell) = γ.trace := by
  change (∫ x, (γ.densityENN x).toReal ∂μcell) = _
  rw [integral_toReal γ.densityENN_aemeasurable γ.densityENN_lt_top_ae,
    γ.lintegral_densityENN]
  exact ENNReal.toReal_ofReal (tsum_nonneg γ.occ_nonneg)

/-- Each quadratic form of the represented operator is the occupation-weighted square
of its overlaps. This is independent of the unused part of the kernel. -/
theorem operator_quadratic (γ : DensityMatrix) (f : Lp ℂ 2 μcell) :
    (inner ℂ f (γ.operator f)).re = ∑' i, γ.n i * ‖inner ℂ (γ.vector i) f‖ ^ 2 := by
  have he := ((innerSL ℂ f).comp (ContinuousLinearMap.apply ℂ (Lp ℂ 2 μcell) f)).map_tsum γ.operator_summable
  have hs := (γ.operator_summable.map (ContinuousLinearMap.apply ℂ (Lp ℂ 2 μcell) f)
    (ContinuousLinearMap.apply ℂ (Lp ℂ 2 μcell) f).continuous).map (innerSL ℂ f) (innerSL ℂ f).continuous
  have hre := Complex.reCLM.map_tsum hs
  change (inner ℂ f (γ.operator f)).re = _
  rw [show inner ℂ f (γ.operator f) = ∑' i,
      inner ℂ f (((γ.n i : ℂ) • rankOne ℂ (γ.vector i) (γ.vector i)) f) from he]
  change (∑' i, inner ℂ f (((γ.n i : ℂ) • rankOne ℂ (γ.vector i) (γ.vector i)) f)).re =
    ∑' i, (inner ℂ f (((γ.n i : ℂ) • rankOne ℂ (γ.vector i) (γ.vector i)) f)).re at hre
  rw [hre]
  apply tsum_congr
  intro i
  simp only [smul_apply, rankOne_apply, inner_smul_right, ← mul_assoc]
  rw [← inner_conj_symm f (γ.vector i), mul_assoc, Complex.mul_conj]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.normSq_eq_norm_sq]

/-- The operator satisfies the lower and upper Pauli quadratic bounds. -/
theorem operator_pauli (γ : DensityMatrix) (f : Lp ℂ 2 μcell) :
    0 ≤ (inner ℂ f (γ.operator f)).re ∧ (inner ℂ f (γ.operator f)).re ≤ 2 * ‖f‖ ^ 2 := by
  rw [γ.operator_quadratic]
  constructor
  · exact tsum_nonneg fun i => mul_nonneg (γ.occ_nonneg i) (sq_nonneg _)
  · have hs := γ.orthonormal_vector.inner_products_summable f
    have hcomp : Summable (fun i => γ.n i * ‖inner ℂ (γ.vector i) f‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun i => mul_nonneg (γ.occ_nonneg i) (sq_nonneg _))
        (fun i => mul_le_mul_of_nonneg_right (γ.occ_le_two i) (sq_nonneg _)) (hs.mul_left 2)
    calc
      _ ≤ ∑' i, 2 * ‖inner ℂ (γ.vector i) f‖ ^ 2 := hcomp.tsum_le_tsum
        (fun i => mul_le_mul_of_nonneg_right (γ.occ_le_two i) (sq_nonneg _)) (hs.mul_left 2)
      _ = 2 * ∑' i, ‖inner ℂ (γ.vector i) f‖ ^ 2 := tsum_mul_left
      _ ≤ 2 * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_left (γ.orthonormal_vector.tsum_inner_products_le f) (by norm_num)

lemma operator_quadratic_im_zero (γ : DensityMatrix) (f : Lp ℂ 2 μcell) :
    (inner ℂ f (γ.operator f)).im = 0 := by
  have he := ((innerSL ℂ f).comp (ContinuousLinearMap.apply ℂ (Lp ℂ 2 μcell) f)).map_tsum γ.operator_summable
  have hs := (γ.operator_summable.map (ContinuousLinearMap.apply ℂ (Lp ℂ 2 μcell) f)
    (ContinuousLinearMap.apply ℂ (Lp ℂ 2 μcell) f).continuous).map (innerSL ℂ f) (innerSL ℂ f).continuous
  have hi := Complex.imCLM.map_tsum hs
  calc
    (inner ℂ f (γ.operator f)).im =
        (∑' i, inner ℂ f (((γ.n i : ℂ) • rankOne ℂ (γ.vector i) (γ.vector i)) f)).im := congrArg Complex.im he
    _ = ∑' i, (inner ℂ f (((γ.n i : ℂ) • rankOne ℂ (γ.vector i) (γ.vector i)) f)).im := hi
    _ = 0 := by
      apply (tsum_congr (g := fun _ : ℕ => (0 : ℝ)) ?_).trans (by simp)
      intro i
      simp only [smul_apply, rankOne_apply, inner_smul_right, ← mul_assoc]
      rw [← inner_conj_symm f (γ.vector i), mul_assoc, Complex.mul_conj]
      simp

/-- Positivity is proved for the actual bounded operator, not stored as an input field. -/
theorem operator_isPositive (γ : DensityMatrix) : γ.operator.IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro f
  constructor
  · apply Complex.ext
    · simp
    · rw [← inner_conj_symm (γ.operator f) f, Complex.conj_im, γ.operator_quadratic_im_zero]
      simp
  · rw [← inner_conj_symm (γ.operator f) f]
    change 0 ≤ (starRingEnd ℂ (inner ℂ f (γ.operator f))).re
    rw [Complex.conj_re]
    exact (γ.operator_pauli f).1

end ThermalCrystals.DensityMatrix
