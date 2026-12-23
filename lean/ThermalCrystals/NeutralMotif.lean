module

public import ThermalCrystals.Defs

/-! The crystal: finitely many nuclei with positive charges at different positions in the
primitive cell, with integer total charge. The nuclear charge of a supercell equals its number of
electrons. -/

@[expose] public noncomputable section

namespace ThermalCrystals

namespace NeutralMotif

variable {Λ : Lattice} (M : NeutralMotif Λ)

local instance : Fintype M.Site := M.fintypeSite
local instance : Nonempty M.Site := M.nonemptySite

/-- The total nuclear charge of the supercell. -/
def supercellCharge (L : ℕ) : ℝ :=
  ∑ _j : Fin 3 → Fin L, (∑ a, M.charge a)

/-- The total nuclear charge of the supercell of size `L` is `q L³`. -/
theorem supercell_charge_eq {L : ℕ} :
    supercellCharge M L = ((M.q * L ^ 3 : ℕ) : ℝ) := by
  simp only [supercellCharge, ← M.charge_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  ring

/-- The cubic lattice with period one. -/
def cubicLattice : Lattice where
  A := 1
  det_ne_zero := by simp

end NeutralMotif

end ThermalCrystals
