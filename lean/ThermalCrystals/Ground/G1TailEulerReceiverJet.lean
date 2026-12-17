import ThermalCrystals.Ground.G1TailEulerReceiverProfile
import ThermalCrystals.Ground.G1ReceiverEulerShellStatements
import ThermalCrystals.Ground.G1ReceiverProductJet
import ThermalCrystals.Ground.TheoremJBSourceMultiplier
import ThermalCrystals.Ground.TwoHoleShellRatesChartCutoff

/-! # The receiver jet of the actual once-dilated multiplier -/

noncomputable section
open Set Metric MeasureTheory Filter
open scoped ContDiff

namespace ThermalCrystals.Ground

namespace GroundCell
open PhysicalBoundary Transport GateKinetic SpectatorSymbol

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n" => M.q * l ^ 3 - 2
local notation "K" => ColumnSpace' S n

/-- Use the literal length-two Leibniz array, with no change to the source jet. -/
def g1TailEulerReceiverProduct {S' : Lattice} {n' : ℕ}
    (T : List (Fin 3) → Phys → ColumnIndex' n' → ℝ)
    (J : List (Fin 3) → Phys → ColumnSpace' S' n') : List (Fin 3) → Phys → ColumnSpace' S' n'
  | [], y => spectatorMul' S' n' (T [] y) (J [] y)
  | [i], y => spectatorMul' S' n' (T [] y) (J [i] y) + spectatorMul' S' n' (T [i] y) (J [] y)
  | [i,j], y => spectatorMul' S' n' (T [] y) (J [i,j] y) +
      (spectatorMul' S' n' (T [i] y) (J [j] y) + spectatorMul' S' n' (T [j] y) (J [i] y) +
        spectatorMul' S' n' (T [i,j] y) (J [] y))
  | _ :: _ :: _ :: _, _ => 0

end GroundCell
end ThermalCrystals.Ground
