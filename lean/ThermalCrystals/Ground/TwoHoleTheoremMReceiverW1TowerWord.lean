import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerBox
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Squared

/-! # Signed rows on the receiver chart with a separate paired seed mask -/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity

variable {n p : ℕ} {Q E H : Type}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "Z" => Space n × Phys
local notation "Sheet" => List (Fin n) → List (Fin 3) → Z → H
local notation "IdH" => ContinuousLinearMap.id ℝ H

/-- The paired seed carries the δ mask already. Each selected row is read
from a whole mapped jet, without gluing different orders into a weak jet. -/
def m1TowerSeedSheet (L : H →L[ℝ] H) (U : Sheet) : Sheet :=
  fun a v z => if v.length = 2 then L (U a v z) else U a v z

end ThermalCrystals.Ground.LiftRegularity
