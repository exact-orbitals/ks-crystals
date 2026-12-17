import ThermalCrystals.Ground.AngularProjection

/-! # Radial factors pass through the angular coefficient

A factor that depends on `x` only through `‖x‖` is constant on each sphere, so it leaves the
angular coefficient at radius `r ≥ 0` as a scalar. No integrability is needed. -/

noncomputable section
open MeasureTheory
namespace ThermalCrystals.Ground

theorem angCoeff_radial_mul (k : SphIdx) (f : ℝ → ℂ) (u : Phys → ℂ) {r : ℝ} (hr : 0 ≤ r) :
    angCoeff k (fun x => f ‖x‖ * u x) r = f r * angCoeff k u r := by
  unfold angCoeff
  rw [← integral_const_mul]
  congr 1
  funext ω
  have hω : ‖(ω : Phys)‖ = 1 := by simp
  have hn : ‖r • (ω : Phys)‖ = r := by rw [norm_smul, hω, Real.norm_eq_abs, abs_of_nonneg hr, mul_one]
  simp only [hn]
  rw [mul_smul_comm]

end ThermalCrystals.Ground
