module

public import ThermalCrystals.Ground.AxisBootstrapLaplacian

/-! # Affine translations and dilations of the test functions -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology ContDiff
namespace ThermalCrystals.Ground.AxisBootstrap

/-- The affine dilation multiplies the first derivative by the two scalar factors. -/
theorem affine_derivative {d : ℕ} {f : Chart d → ℝ} (hf : ContDiff ℝ ∞ f)
    (b a : ℝ) (w z v : Chart d) : fderiv ℝ (fun x => b*f (w+a•x)) z v =
      (b*a)*fderiv ℝ f (w+a•z) v := by
  have hi := (hasFDerivAt_const (𝕜 := ℝ) w z).add ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul a)
  have h := ((((hf.differentiable (by simp)).differentiableAt.hasFDerivAt).comp z hi).const_mul b).fderiv
  change fderiv ℝ (fun x => b*f (w+a•x)) z = _ at h
  rw [h]
  simp [smul_eq_mul]
  ring

/-- The Laplacian transforms by the square of the dilation factor. -/
theorem affine_laplacian {d : ℕ} {f : Chart d → ℝ} (hf : ContDiff ℝ ∞ f)
    (b a : ℝ) (w z : Chart d) :
    laplacian (fun x => b*f (w+a•x)) z = (b*a^2)*laplacian f (w+a•z) := by
  have hf' (i : Coord d) : ContDiff ℝ ∞ (fun x => fderiv ℝ f x (axis i)) :=
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  simp only [laplacian,affine_derivative hf,affine_derivative (hf' _)]
  rw [← Finset.mul_sum]
  ring

end ThermalCrystals.Ground.AxisBootstrap
