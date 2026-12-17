import ThermalCrystals.Ground.LiftPhysicalEnergyStep
import ThermalCrystals.Ground.LiftInteriorSquaredMask

/-! # Recover the physical transverse-source jet from the preceding mixed rows -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

open private gradient_add jetColumn_gradient from ThermalCrystals.Ground.LiftPhysicalDriftSource

end ThermalCrystals.Ground.LiftRegularity
