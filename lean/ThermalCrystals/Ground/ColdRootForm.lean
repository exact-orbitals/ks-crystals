import ThermalCrystals.Ground.NormingExteriorForm
import ThermalCrystals.Ground.TransportChart

noncomputable section
set_option autoImplicit false

namespace ThermalCrystals.Ground.ColdGain
open PhysicalBoundary Transport

/-- Cell coordinates divide physical distances by the supercell side length. -/
abbrev maskCellRadius (l : ℕ) (r : ℝ) : ℝ := r / (l : ℝ)

/-- The root and its derivatives use the same exterior form at half the
physical cutoff radius, expressed in cell coordinates. -/
abbrev RootExteriorForm {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (hN : 2 ≤ M.q*l^3)
    (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (c R : Phys) (δ C : ℝ) :=
  E.NormingExteriorForm (n := M.q*l^3-2) (Nat.sub_add_cancel hN).symm g
    (cellPoint (Λ.supercell l hl) c) (cellPoint (Λ.supercell l hl) R) (maskCellRadius l (δ/2)) C

end ThermalCrystals.Ground.ColdGain
