import ThermalCrystals.Ground.OneHoleResidualSourceStatements
import ThermalCrystals.Ground.OneHoleJetPropG

/-! # Prop G for the residual increment

The regular increment `oneHoleResidualIncrement` of the one-hole residual source equals the
one-tag increment `twoHoleOneTagIncrement` at the receiver `cellPoint S c`, with the spectators
as exterior charges. The spectator–spectator and spectator–nucleus energies cancel in the
difference, and the own-site regularization `twoHoleOwnRegular` turns into the pole
correction through `oneHoleNuclearPart_eq`.

* `oneHoleResidualIncrement_eq_oneTag`: the identity, for every displacement `x`.
-/

noncomputable section

namespace ThermalCrystals.Ground

open PhysicalBoundary Transport

/-- The residual increment is the one-tag increment at the receiver. -/
theorem oneHoleResidualIncrement_eq_oneTag {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ}
    {hl : 1 ≤ l} (E : GroundCell M l hl)
    (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (c x : Phys)
    (q : SectorConfig (spectators M l)) :
    oneHoleResidualIncrement E g c x q =
      twoHoleOneTagIncrement M l hl g (cellPoint (Λ.supercell l hl) c) x q := by
  classical
  let S := Λ.supercell l hl
  have h0 : greenProjection S 0 = 0 := by
    have h := cellPoint_add S 0 0
    rw [add_zero] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  have hx : cellPoint S (c + x) = cellPoint S c + greenProjection S x := cellPoint_add S c x
  have N := oneHoleNuclearPart_eq M l hl g (cellPoint S c)
  simp only at N
  unfold oneHoleResidualIncrement twoHoleOneTagIncrement twoHoleTaggedPotential holeCoulomb
  rw [N x, N 0, h0, add_zero, hx]
  ring

end ThermalCrystals.Ground
