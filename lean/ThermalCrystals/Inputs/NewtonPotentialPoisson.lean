import ThermalCrystals.Defs
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# Euclidean Newton potential

The classical distributional fundamental-solution law in physical three
dimensions, in the `4π` convention. The periodic transfer is proved in
`ThermalCrystals.GreenSmearing`.
-/

open MeasureTheory
open scoped ContDiff Convolution Laplacian

namespace ThermalCrystals

/-- The fundamental-solution identity and its Newton potential version on
Euclidean space. Evans, *Partial Differential Equations*, 2nd ed., §2.2.1,
the Laplace fundamental solution (3) and Theorem 1 (solving Poisson's equation).
The weak test normalization here is obtained by multiplying the fundamental
solution in dimension three by `4π`. -/
structure NewtonPotentialPoisson : Prop where
  point : ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, ‖x‖⁻¹ * (-(Δ φ) x)) = (4 * Real.pi) * φ 0
  density : ∀ f φ : Phys → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, ((fun y : Phys => ‖y‖⁻¹) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f) x *
      (-(Δ φ) x)) = (4 * Real.pi) * (∫ x, f x * φ x)

end ThermalCrystals
