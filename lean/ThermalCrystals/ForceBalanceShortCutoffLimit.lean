module

public import ThermalCrystals.ForceBalanceShortCutoff

/-! # Removing the cutoff of the short-range kernel -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace ThermalCrystals.ForceBalance

/-- As the radius of the cutoff goes to zero, the integrals with the cut-off kernel and with its
gradient converge, by dominated convergence with the functions `1/|z|` and `1/|z|²`. -/
theorem shortCutoff_pairing_limit {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {a : ℝ} {η : Phys → ℝ} (hη : GreenSmear a η)
    {z : X → Phys} (mz : Measurable z) (off : ∀ᵐ x ∂μ, z x ≠ 0) (v : Phys)
    {A B : X → ℂ} (mA : AEStronglyMeasurable A μ) (mB : AEStronglyMeasurable B μ)
    (one : Integrable (fun x => ‖z x‖⁻¹ * ‖A x‖) μ)
    (two : Integrable (fun x => (‖z x‖^2)⁻¹ * ‖B x‖) μ) :
    Tendsto (fun r : ℝ => ∫ x, (shortCutoff η r (z x):ℂ)*A x ∂μ) (𝓝[>] 0)
      (𝓝 (∫ x, (shortKernel η (z x):ℂ)*A x ∂μ)) ∧
    Tendsto (fun r : ℝ => ∫ x, (fderiv ℝ (shortCutoff η r) (z x) v :ℂ)*B x ∂μ) (𝓝[>] 0)
      (𝓝 (∫ x, (fderiv ℝ (shortKernel η) (z x) v :ℂ)*B x ∂μ)) := by
  constructor
  · apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖z x‖⁻¹ * ‖A x‖)
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact (Complex.continuous_ofReal.measurable.comp ((shortCutoff_smooth hη hr).continuous.measurable.comp mz)).aestronglyMeasurable.mul mA
    · filter_upwards [self_mem_nhdsWithin] with r _
      filter_upwards [off] with x hx
      rw [norm_mul,Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (shortCutoff_size hη r hx) (norm_nonneg _)
    · exact one
    · filter_upwards [off] with x hx
      apply tendsto_const_nhds.congr'
      exact (shortCutoff_eventual η hx).mono fun _ hr => congrArg (fun t : ℝ => (t:ℂ)*A x) hr.1.symm
  · obtain ⟨D,hD,grad⟩ := shortCutoff_gradient_bound hη
    apply tendsto_integral_filter_of_dominated_convergence (fun x => (D*‖v‖)*((‖z x‖^2)⁻¹*‖B x‖))
    · filter_upwards [self_mem_nhdsWithin] with r _
      exact (Complex.continuous_ofReal.measurable.comp ((measurable_fderiv_apply_const (𝕜:=ℝ) (shortCutoff η r) v).comp mz)).aestronglyMeasurable.mul mB
    · filter_upwards [self_mem_nhdsWithin] with r hr
      filter_upwards [off] with x hx
      rw [norm_mul,Complex.norm_real]
      have op := (fderiv ℝ (shortCutoff η r) (z x)).le_opNorm v
      have bound := op.trans (mul_le_mul_of_nonneg_right (grad (show 0 < r from hr) hx) (norm_nonneg _))
      calc
        _ ≤ (D/‖z x‖^2 * ‖v‖) * ‖B x‖ := mul_le_mul_of_nonneg_right bound (norm_nonneg _)
        _ = _ := by ring
    · exact two.const_mul _
    · filter_upwards [off] with x hx
      apply tendsto_const_nhds.congr'
      exact (shortCutoff_eventual η hx).mono fun _ hr => congrArg (fun T : Phys →L[ℝ] ℝ => (T v:ℂ)*B x) hr.2.symm

end ThermalCrystals.ForceBalance
