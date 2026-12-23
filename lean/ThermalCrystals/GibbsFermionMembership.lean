module

public import ThermalCrystals.PeriodicGreenSymbol
public import ThermalCrystals.SectorKinetic
public import ThermalCrystals.CanonicalGibbsWeights

/-! The interacting eigenstates are antisymmetric. -/

@[expose] public section

namespace ThermalCrystals.Interacting
variable {Λ : Lattice}

/-- Every interacting eigenstate is antisymmetric. -/
theorem GibbsCell.orbitalKets_fermionic {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
    (B : GibbsCell M β l hl) (j : ℕ) : B.ψ j ∈ FermionSpace (Λ.supercell l hl) (M.q*l^3) := by
  have h := B.member j
  cases eq : B.trace with
  | full => simpa [eq,SpinTrace.space] using h
  | fixed k => exact ((mem_spinSector ..).mp (by simpa [eq,SpinTrace.space] using h)).1

/-- The eigenstate `ψⱼ` as an element of the antisymmetric space. -/
def GibbsCell.fermionKet {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
    (B : GibbsCell M β l hl) (j : ℕ) : FermionSpace (Λ.supercell l hl) (M.q*l^3) :=
  ⟨B.ψ j,B.orbitalKets_fermionic j⟩

end ThermalCrystals.Interacting
