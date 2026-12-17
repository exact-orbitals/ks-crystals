import ThermalCrystals.Ground.OneHoleResidualAssembly
import ThermalCrystals.Ground.FieldWeightedJetStatements

/-!
# Using the frozen uniform residual in the nuclear chart

The residual is an input, not constructed here. The same witness controls the physical
hole form. The estimate is proportional to the mass norm and does not assert a separate
uniform mass, count-moment or restored-field bound.
-/

noncomputable section

open scoped InnerProductSpace

namespace ThermalCrystals.Ground

open PhysicalBoundary

/-- Pair the physical trace residual with the trace itself. Both residual interfaces subtract
the same ground energy and omit the constant tag–nucleus contribution to the potential. -/
theorem oneHoleNuclear_holeForm_eq_residual_pairing {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} {E : GroundCell M l hl} {c : Phys}
    {z R_z : ColumnSpace (Λ.supercell l hl) (spectators M l)}
    (hres : IsOneHoleSpectatorResidual E c z R_z) :
    Transport.holeForm E (Transport.cellPoint (Λ.supercell l hl) c) z = (inner ℂ z R_z).re := by
  exact FieldWeightedJets.jetHoleForm_eq_re_inner_of_residual ⟨hres.opDomain, hres.slice_residual⟩

end ThermalCrystals.Ground
