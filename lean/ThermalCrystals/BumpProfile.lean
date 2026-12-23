module

public import ThermalCrystals.Defs
public import Common.Analysis.OneElectronH0
public import Common.Analysis.TestFnOps

/-! A fixed smooth radial profile `u` with `∫ u² = 1`, supported in the unit ball, and its
rescaled copies, used to spread the electrons of a crowded ball. -/

open MeasureTheory Set Finset Module RealAnalysis.WeakGradient RealAnalysis.H1
open scoped ContDiff ENNReal

@[expose] public noncomputable section

namespace ThermalCrystals
namespace Crowding

/-- The reference unit density is `u²`, where `u` is a nonnegative smooth test function. -/
structure UnitBump (u : Phys → ℝ) : Prop where
  root_test : u ∈ CoulombSystems.testFns (Metric.ball 0 1)
  root_nonneg : ∀ x, 0 ≤ u x
  mass : (∫ x, u x ^ 2) = 1

/-- Half the distance from `y` to the sphere of radius `R` about `x₀`: the radius of the ball over
which an electron at `y` is spread. -/
def tagRadius (x₀ : Phys) (R : ℝ) (y : Phys) : ℝ := (R - ‖y - x₀‖) / 2

/-- Square root of one bump with center `y` and radius `a`. -/
def bumpRoot (u : Phys → ℝ) (a : ℝ) (y x : Phys) : ℝ :=
  Real.sqrt ((a ^ 3)⁻¹) * u (a⁻¹ • (x - y))

private theorem root_sq (u : Phys → ℝ) {a : ℝ} (ha : 0 < a) (y x : Phys) :
    (bumpRoot u a y x) ^ 2 = (a ^ 3)⁻¹ * u (a⁻¹ • (x - y)) ^ 2 := by
  rw [bumpRoot, mul_pow, Real.sq_sqrt (by positivity)]

theorem scaled_integral (f : Phys → ℝ) {a : ℝ} (ha : 0 < a) (y : Phys) :
    (∫ x, f (a⁻¹ • (x - y))) = a ^ 3 * (∫ x, f x) := by
  rw [integral_sub_right_eq_self (fun x => f (a⁻¹ • x)) y,
    Measure.integral_comp_inv_smul_of_nonneg volume f ha.le, finrank_euclideanSpace_fin, smul_eq_mul]

/-- The density of each scaled bump has mass one. -/
theorem bump_mass {u : Phys → ℝ} (hu : UnitBump u) {a : ℝ} (ha : 0 < a) (y : Phys) :
    (∫ x, (bumpRoot u a y x) ^ 2) = 1 := by
  simp_rw [root_sq u ha]
  rw [integral_const_mul, scaled_integral (fun x => u x ^ 2) ha, hu.mass, mul_one,
    inv_mul_cancel₀ (pow_ne_zero _ ha.ne')]

end Crowding

end ThermalCrystals
