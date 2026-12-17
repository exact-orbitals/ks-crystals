import ThermalCrystals.Ground.OneHoleTraceCount
import ThermalCrystals.Ground.OneHoleResidualAssembly

/-! # Dyadic field tails for the one-hole trace -/

noncomputable section
open MeasureTheory Metric Set
open scoped ENNReal

namespace ThermalCrystals.Ground
open PhysicalBoundary Transport

/-- One plus the translated field energy, before conditioning on a tagged particle. -/
def oneHolePatchWeight {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (η : NeutralSmear) (r : ℝ) (y : Phys)
    (X : Fin (M.q * l ^ 3) → Cell × Fin 2) : ℝ :=
  1 + WardShell.fieldEnergy (closedBall 0 r)
    (smearChart (Λ.supercell l hl) E.cell.green η (chargeList M hl X)
      (toCoord (Λ.supercell l hl) y))

end ThermalCrystals.Ground
