import ThermalCrystals.Ground.LiftRowBounds
import ThermalCrystals.Ground.ColdCrossing
import ThermalCrystals.Ground.LiftWeightedLocalized

/-! # Localize one signed equation

Only the value and the first derivatives of the wide observation
enter the cutoff error. The argument works for any ambient Hilbert
space and does not use a representation by a mixed jet.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped BoundedContinuousFunction

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity

variable {n : ℕ} {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {I : F →L[ℝ] H}

def cutoffSize (χ : Cutoff n) : ℝ := ‖(χ : Space n →ᵇ ℝ)‖

end ThermalCrystals.Ground.ColdGain
