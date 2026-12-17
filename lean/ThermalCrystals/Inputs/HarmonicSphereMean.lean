import ThermalCrystals.Defs

open MeasureTheory Set Metric

namespace ThermalCrystals

/-- The 3D spherical mean-value property for a real harmonic function, in unit
sphere coordinates with unnormalized surface measure. The field is the sphere
identity in Evans, *Partial Differential Equations*, 2nd ed., §2.2.2, Theorem 2. -/
structure HarmonicSphereMean (f : Phys → ℝ) : Prop where
  mean : ∀ (y : Phys) (r : ℝ), 0 < r →
    InnerProductSpace.HarmonicOnNhd f (closedBall y r) →
    (∫ θ : sphere (0 : Phys) 1, f (y + r • (θ : Phys)) ∂(volume : Measure Phys).toSphere) =
      (volume : Measure Phys).toSphere.real univ * f y

end ThermalCrystals
