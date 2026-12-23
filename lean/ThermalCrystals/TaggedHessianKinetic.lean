module

public import ThermalCrystals.SpectatorTransferGraph
public import ThermalCrystals.ForceBalanceGibbsWeakForce
public import ThermalCrystals.GibbsFermionMembership

/-! # The commutator of a move with the kinetic energy -/

@[expose] public noncomputable section
set_option maxHeartbeats 1200000
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.Spectator
open Interacting
theorem fermionKin_mem (S : Lattice) {N : ℕ} (u : FermionSpace S N) (hu : sectorMemH2 S u.val) :
    sectorKinOp S u.val hu ∈ FermionSpace S N := by
  obtain ⟨h,hh⟩ := fermionProjection_graph S u.val hu
  simp only [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] at hh
  rw [hh]
  exact Subtype.property _

/-- The kinetic energy operator on antisymmetric `H²` functions. -/
def fermionKin (S : Lattice) {N : ℕ} (u : FermionSpace S N) (hu : sectorMemH2 S u.val) : FermionSpace S N :=
  ⟨sectorKinOp S u.val hu,fermionKin_mem S u hu⟩

private theorem create_graph (S : Lattice) {n : ℕ} (g : SpinOrbital S) (hg : sectorMemH2 S (oneElectron S g))
    (u : FermionSpace S n) (hu : sectorMemH2 S u.val) :
    ∃ d : sectorMemH2 S (createMode g u).val, fermionKin S (createMode g u) d =
      createMode (kineticOrbital S g hg) u + createMode g (fermionKin S u hu) := by
  obtain ⟨d,hd⟩ := createMode_graph S g hg u hu
  refine ⟨d,Subtype.ext ?_⟩
  change sectorKinOp S _ d = _
  rw [hd,map_add,Submodule.coe_add,smul_add]
  rfl

private theorem remove_graph (S : Lattice) {n : ℕ} (f : SpinOrbital S) (hf : sectorMemH2 S (oneElectron S f))
    (u : FermionSpace S (n+1)) (hu : sectorMemH2 S u.val) :
    ∃ d : sectorMemH2 S ((createMode f).adjoint u).val, fermionKin S ((createMode f).adjoint u) d =
      (createMode f).adjoint (fermionKin S u hu) - (createMode (kineticOrbital S f hf)).adjoint u := by
  obtain ⟨d,hd⟩ := createMode_adjoint_graph S f hf u hu
  refine ⟨d,Subtype.ext ?_⟩
  change sectorKinOp S _ d = _
  rw [hd,Submodule.coe_sub,createMode_adjoint_val,createMode_adjoint_val,smul_sub]
  rfl

private theorem graph_cancel {X : Type*} [AddCommGroup X] (a b c : X) :
    a+(b-c)-b=a-c := by abel

/-- **The commutator of a move with the kinetic energy** is the move with the kinetic energy
applied to the new orbital minus the move with the kinetic energy applied to the removed orbital.
-/
theorem replacement_kinetic_commutator (S : Lattice) {n : ℕ} (f g : SpinOrbital S)
    (hf : sectorMemH2 S (oneElectron S f)) (hg : sectorMemH2 S (oneElectron S g))
    (u : FermionSpace S (n+1)) (hu : sectorMemH2 S u.val) :
    let A (v : FermionSpace S (n+1)) := createMode g ((createMode f).adjoint v)
    ∃ d : sectorMemH2 S (A u).val, fermionKin S (A u) d - A (fermionKin S u hu) =
      createMode (kineticOrbital S g hg) ((createMode f).adjoint u) -
        createMode g ((createMode (kineticOrbital S f hf)).adjoint u) := by
  intro A
  obtain ⟨df,eqf⟩ := remove_graph S f hf u hu
  obtain ⟨dg,eqg⟩ := create_graph S g hg ((createMode f).adjoint u) df
  refine ⟨dg,?_⟩
  dsimp only [A]
  have rep := congrArg (createMode g) eqf
  rw [map_sub] at rep
  exact (congrArg (· - _) (eqg.trans (congrArg (_ + ·) rep))).trans (graph_cancel _ _ _)

end ThermalCrystals.Spectator
namespace ThermalCrystals.Interacting
open Spectator
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

/-- The Coulomb energy times a Gibbs eigenfunction is antisymmetric. -/
theorem GibbsCell.coulombKet_fermionic (B : GibbsCell M β l hl) (j : ℕ) :
    B.coulombKet j ∈ FermionSpace (Λ.supercell l hl) (M.q*l^3) := by
  let u := (⟨B.ψ j,B.orbitalKets_fermionic j⟩ : FermionSpace (Λ.supercell l hl) (M.q*l^3))
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ u.property) (fermionKin_mem _ u (B.graph j))

end ThermalCrystals.Interacting
