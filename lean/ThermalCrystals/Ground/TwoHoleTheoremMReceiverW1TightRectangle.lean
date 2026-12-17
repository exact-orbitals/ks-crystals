import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TightForm
import ThermalCrystals.Ground.LiftMixedWindow
import ThermalCrystals.Ground.TwoHoleTheoremMFinalRectangle

/-! # The frozen receiver rectangle on a smaller common window -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.M1Tight
open LiftRegularity ShellRates

variable {n d p : ℕ} {L C : ℝ}
local notation "P" => Space n × Phys

private theorem window_sub (hL : 0 < L) :
    tsupport (⇑(window n hL)) ⊆ ball (0 : P) L := by
  exact window_support hL

/-- One pre-cell envelope for the two kinetic rectangles and the form. -/
def radiusBudget (n p : ℕ) (hL : 0 < L) (C : ℝ) : ℝ :=
  let χ := window n hL
  Real.sqrt (max (budget C χ (p+1) 2) (max (budget C χ p 3) (budget C χ p 2)))

attribute [local instance] InnerProductSpace.complexToReal
variable {K Q : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
local notation "N" => 2*d+3
local notation "Z" => PartialWaveSpace d × Phys
local notation "Sheet" H:max => List (Fin N) → List (Fin 3) → Z → H

end ThermalCrystals.Ground.M1Tight
