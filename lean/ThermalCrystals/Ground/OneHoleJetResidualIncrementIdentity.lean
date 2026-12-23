module

public import ThermalCrystals.Ground.OneHoleResidualSourceForms
public import ThermalCrystals.Ground.OneHoleJetIncrementDerivatives

/-! The residual increment of the one-hole column equals the one-tag potential increment, since the
spectator-only terms cancel. -/

@[expose] public noncomputable section

namespace ThermalCrystals.Ground

open Interacting Transport

/-- The residual increment is the one-tag increment at the centre. -/
theorem oneHoleResidualIncrement_eq_oneTag {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ}
    {hl : 1 ≤ l} (E : GroundCell M l hl)
    (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (c x : Phys)
    (q : SectorConfig (spectators M l)) :
    oneHoleResidualIncrement E g c x q =
      twoHoleOneTagIncrement M l hl g (reducePosition (Λ.supercell l hl) c) x q := by
  classical
  let S := Λ.supercell l hl
  have h0 : greenProjection S 0 = 0 := by
    have h := reducePosition_add S 0 0
    rw [add_zero] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  have hx : reducePosition S (c + x) = reducePosition S c + greenProjection S x := reducePosition_add S c x
  have N := oneHoleNuclearPart_eq M l hl g (reducePosition S c)
  simp only at N
  unfold oneHoleResidualIncrement twoHoleOneTagIncrement twoHoleTaggedPotential holeCoulomb
  rw [N x, N 0, h0, add_zero, hx]
  ring

end ThermalCrystals.Ground
