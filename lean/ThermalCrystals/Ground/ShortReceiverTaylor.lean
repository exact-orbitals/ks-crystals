import ThermalCrystals.Ground.ShortMeasured
import ThermalCrystals.Ground.TheoremJRowSplitHessian

noncomputable section
set_option autoImplicit false
open Metric
namespace ThermalCrystals.Ground.JOrigin

/-- Linear size of the receiver increment on the same ball as the Hessian expansion. -/
theorem receiver_le {u : Phys → ℝ} {a C : ℝ} (zero : u 0 = 0)
    (smooth : ContDiffOn ℝ 3 u (ball 0 a))
    (bound : ∀ n : ℕ, 1 ≤ n → n ≤ 3 → ∀ x ∈ ball (0 : Phys) a,
      ‖iteratedFDeriv ℝ n u x‖ ≤ C)
    {y : Phys} (hy : y ∈ ball (0 : Phys) a) : |u y| ≤ C * ‖y‖ := by
  have ha : 0 < a := (norm_nonneg _).trans_lt (mem_ball_zero_iff.mp hy)
  have diff : ∀ x ∈ ball (0 : Phys) a, DifferentiableAt ℝ u x :=
    fun x hx => (smooth.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by norm_num)
  have cap : ∀ x ∈ ball (0 : Phys) a, ‖fderiv ℝ u x‖ ≤ C := by
    intro x hx
    rw [← norm_iteratedFDeriv_one]
    exact bound 1 le_rfl (by decide) x hx
  have h := (convex_ball (0 : Phys) a).norm_image_sub_le_of_norm_fderiv_le
    diff cap (mem_ball_self ha) hy
  simpa only [zero, sub_zero, Real.norm_eq_abs] using h

end ThermalCrystals.Ground.JOrigin
