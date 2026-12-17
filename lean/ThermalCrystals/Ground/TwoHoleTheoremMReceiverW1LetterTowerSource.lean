import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterTowerDrift
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1AdjointPrice

/-! # The ordered ordinary source of the sharp receiver letter -/

noncomputable section
open MeasureTheory
open scoped BoundedContinuousFunction
namespace ThermalCrystals.Ground.LiftRegularity
open private price_value price_y_error from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1AdjointPrice
open private x_component from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1BaseSource
open private cut_rows from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Flux

variable {n p : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "IdH" => ContinuousLinearMap.id ℝ H

private theorem tower_lower {v : Column n H} {b : List (Fin n) → ℝ}
    (h : TopZeroHasRows (p+1) v b) : TopZeroHasRows p v b := by
  obtain ⟨U,e,d,c⟩ := h
  exact ⟨U,e,fun a ha => d a (by omega),fun a ha => c a (by omega)⟩

private def towerXCost (p : ℕ) (χ : Cutoff n) (b : List (Fin n) → ℝ)
    (i : Fin n) (a : List (Fin n)) : ℝ :=
  topZeroCutCost (cutDeriv i χ) a * topZeroWordSum p (fun w => b (w ++ [i])) +
    |(1/2 : ℝ)| * (topZeroCutCost (cutDeriv i (cutDeriv i χ)) a * topZeroWordSum p b)

end ThermalCrystals.Ground.LiftRegularity
