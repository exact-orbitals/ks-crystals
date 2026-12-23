module

public import ThermalCrystals.Ground.LiftModeTests

/-! # Project the original form equation onto one lifted mode -/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.LiftRegularity

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
local instance : InnerProductSpace ℝ H := InnerProductSpace.complexToReal

/-- The kinetic row tested against a scalar function, before the factor 1/2. -/
def modeKinetic {n : ℕ} (φ : Euclid n → ℝ) (g : Fin n → Euclid n → H) : H :=
  ∫ x, ∑ i, fderiv ℝ φ x (EuclideanSpace.single i (1:ℝ)) • g i x

end ThermalCrystals.Ground.LiftRegularity
