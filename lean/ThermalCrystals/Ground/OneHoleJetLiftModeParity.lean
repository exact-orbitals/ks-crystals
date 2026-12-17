import ThermalCrystals.Ground.TheoremJPi1Basic
import ThermalCrystals.Ground.LiftRealModeMass

/-! # The linear term in degree three

A linear multiplier times the entire odd part is even. This includes
the full three-dimensional dipole subspace with Hilbert coefficients.
The multiplier acts before projecting, and no other product is discarded.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local instance oneHoleModeParityReal : InnerProductSpace ℝ H := InnerProductSpace.complexToReal

def oneHoleEvenPart (u : Phys → H) (x : Phys) : H := (1/2:ℝ) • (u x + u (-x))

end ThermalCrystals.Ground.LiftRegularity
