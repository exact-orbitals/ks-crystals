import ThermalCrystals.PhysicalBoundary
import ThermalCrystals.WardAbsorptionPilot

noncomputable section
namespace ThermalCrystals.PhysicalBoundary
variable {L : Lattice} {M : NeutralMotif L} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

/-- This is the original, per-primitive-cell trace of all diagonal Cartesian
tagged second derivatives. There are no local count factors in this cost. -/
def GibbsCell.tagHessianCost (B : GibbsCell M β l hl) (t : ℕ) : ℝ :=
  ((l:ℝ)^3)⁻¹ * canonicalGibbs B.levels t *
    ∑ i : Fin (M.q*l^3), ∑ j : Fin 3, ‖WardPilot.second (L.supercell l hl) (B.ψ t) i j‖^2

end ThermalCrystals.PhysicalBoundary
