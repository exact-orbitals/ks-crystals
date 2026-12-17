import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerWord
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1EmptyTowerSource
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterTowerSource
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerSeedRead
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1FluxDrift

/-! # Signed paired word from the measured kinetic jet and the lower form columns -/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity
open scoped BoundedContinuousFunction
open private cut_rows from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Flux
open private tower_lower from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterTowerSource

variable {n p : ℕ} {Q E H : Type}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "Z" => Space n × Phys
local notation "Sheet" => List (Fin n) → List (Fin 3) → Z → H
local notation "IdH" => ContinuousLinearMap.id ℝ H

private theorem pair_cut_forms (χ : Cutoff n) (V : E →L[ℝ] Column 3 Q)
    (B₂ Bk Bj : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys))
    (u uj uk : Column n (Column 3 Q)) :
    cutColumn χ (m1FormTerms V B₂ Bk Bj u uj uk) =
      m1FormTerms V B₂ Bk Bj (cutColumn χ u) (cutColumn χ uj) (cutColumn χ uk) := by
  have sub (x y : Column n E) : cutColumn χ (x-y) = cutColumn χ x - cutColumn χ y :=
    (tagCutMap χ).map_sub _ _
  have neg (x : Column n E) : cutColumn χ (-x) = -cutColumn χ x :=
    (tagCutMap χ).map_neg _
  simp only [m1FormTerms,sub,neg,cutColumn_compLp]

/-- Price of the receiver drift before differentiating the y cutoff. -/
def m1TowerDrift (ξ : Cutoff n) (ζ C : ℝ) (k : Fin 3) (a : List (Fin n)) : ℝ :=
  ∑ t, m1DriftCost ζ t k * m1KineticCost ξ C a

/-- Only the kinetic terms use the padded X price. The predecessor
form terms are read at the inner X cutoff. -/
def m1TowerDualCost (p : ℕ) (χ ξ : Cutoff n) (ω : Cutoff 3) (j k : Fin 3)
    (ζ D C : ℝ) (s : List (Fin n) → ℝ) (a : List (Fin n)) : ℝ :=
  topZeroCutCost χ a * topZeroWordSum (p+1) (fun t =>
    (Real.sqrt 2 * Real.sqrt D) * (‖(ω : Phys →ᵇ ℝ)‖ * m1TowerDrift ξ ζ C k t) +
    (m1ChartCost ω * Real.sqrt D) * (topZeroCutCost ξ t * |C|)) + s a

end ThermalCrystals.Ground.LiftRegularity
