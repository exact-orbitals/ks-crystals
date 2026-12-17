import ThermalCrystals.Ground.LiftPhysicalModeEnergyEquation

/-! # Keep the physical spectator test space explicit under closure -/

noncomputable section
open MeasureTheory Set Metric Filter ContinuousLinearMap
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.LiftRegularity

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
local instance closedModeRealInner : InnerProductSpace ℝ H := InnerProductSpace.complexToReal

end ThermalCrystals.Ground.LiftRegularity
