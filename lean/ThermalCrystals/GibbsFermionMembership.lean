import ThermalCrystals.PhysicalBoundary

/-! # Antisymmetry of the allowed physical trace eigenstates -/
namespace ThermalCrystals.PhysicalBoundary
variable {Λ : Lattice}

/-- Every eigenstate in either allowed canonical trace is antisymmetric. -/
theorem GibbsCell.donorKets_fermionic {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
    (B : GibbsCell M β l hl) (j : ℕ) : B.ψ j ∈ FermionSpace (Λ.supercell l hl) (M.q*l^3) := by
  have h := B.member j
  cases eq : B.trace with
  | full => simpa [eq,SpinTrace.space] using h
  | fixed k => exact ((mem_spinSector ..).mp (by simpa [eq,SpinTrace.space] using h)).1

/-- The normalized Gibbs eigenket with its physical fermion membership. -/
def GibbsCell.fermionKet {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
    (B : GibbsCell M β l hl) (j : ℕ) : FermionSpace (Λ.supercell l hl) (M.q*l^3) :=
  ⟨B.ψ j,B.donorKets_fermionic j⟩

end ThermalCrystals.PhysicalBoundary
