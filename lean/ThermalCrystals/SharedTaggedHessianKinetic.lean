import ThermalCrystals.PhysicalSpectatorTransferGraph
import ThermalCrystals.SharedWardGibbsWeakForce
import ThermalCrystals.GibbsFermionMembership

/-! The actual kinetic commutator of the undamped one-electron replacement
in the antisymmetric sector. Both kinetic multipliers use the same physical
supercell. -/
noncomputable section
set_option maxHeartbeats 1200000
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.PhysicalSpectator
open PhysicalBoundary
private abbrev Mode (S : Lattice) := Lp ℂ 2 (spaceSpinMeasure S)
private instance (S : Lattice) (N : ℕ) : CompleteSpace (FermionSpace S N) :=
  (fermionSpace_isClosed S N).completeSpace_coe

theorem fermionKin_mem (S : Lattice) {N : ℕ} (u : FermionSpace S N) (hu : sectorMemH2 S u.val) :
    sectorKinOp S u.val hu ∈ FermionSpace S N := by
  obtain ⟨h,hh⟩ := fermionProjection_graph S u.val hu
  simp only [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] at hh
  rw [hh]
  exact Subtype.property _

def fermionKin (S : Lattice) {N : ℕ} (u : FermionSpace S N) (hu : sectorMemH2 S u.val) : FermionSpace S N :=
  ⟨sectorKinOp S u.val hu,fermionKin_mem S u hu⟩

private theorem create_graph (S : Lattice) {n : ℕ} (g : Mode S) (hg : sectorMemH2 S (oneElectron S g))
    (u : FermionSpace S n) (hu : sectorMemH2 S u.val) :
    ∃ d : sectorMemH2 S (createMode g u).val, fermionKin S (createMode g u) d =
      createMode (probeKinOp S g hg) u + createMode g (fermionKin S u hu) := by
  obtain ⟨d,hd⟩ := createMode_graph S g hg u hu
  refine ⟨d,Subtype.ext ?_⟩
  change sectorKinOp S _ d = _
  rw [hd,map_add,Submodule.coe_add,smul_add]
  rfl

private theorem remove_graph (S : Lattice) {n : ℕ} (f : Mode S) (hf : sectorMemH2 S (oneElectron S f))
    (u : FermionSpace S (n+1)) (hu : sectorMemH2 S u.val) :
    ∃ d : sectorMemH2 S ((createMode f).adjoint u).val, fermionKin S ((createMode f).adjoint u) d =
      (createMode f).adjoint (fermionKin S u hu) - (createMode (probeKinOp S f hf)).adjoint u := by
  obtain ⟨d,hd⟩ := createMode_adjoint_graph S f hf u hu
  refine ⟨d,Subtype.ext ?_⟩
  change sectorKinOp S _ d = _
  rw [hd,Submodule.coe_sub,createMode_adjoint_val,createMode_adjoint_val,smul_sub]
  rfl

private theorem graph_cancel {X : Type*} [AddCommGroup X] (a b c : X) :
    a+(b-c)-b=a-c := by abel

theorem replacement_kinetic_commutator (S : Lattice) {n : ℕ} (f g : Mode S)
    (hf : sectorMemH2 S (oneElectron S f)) (hg : sectorMemH2 S (oneElectron S g))
    (u : FermionSpace S (n+1)) (hu : sectorMemH2 S u.val) :
    let A (v : FermionSpace S (n+1)) := createMode g ((createMode f).adjoint v)
    ∃ d : sectorMemH2 S (A u).val, fermionKin S (A u) d - A (fermionKin S u hu) =
      createMode (probeKinOp S g hg) ((createMode f).adjoint u) -
        createMode g ((createMode (probeKinOp S f hf)).adjoint u) := by
  intro A
  obtain ⟨df,eqf⟩ := remove_graph S f hf u hu
  obtain ⟨dg,eqg⟩ := create_graph S g hg ((createMode f).adjoint u) df
  refine ⟨dg,?_⟩
  dsimp only [A]
  have rep := congrArg (createMode g) eqf
  rw [map_sub] at rep
  exact (congrArg (· - _) (eqg.trans (congrArg (_ + ·) rep))).trans (graph_cancel _ _ _)

end ThermalCrystals.PhysicalSpectator
namespace ThermalCrystals.PhysicalBoundary
open PhysicalSpectator
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

/-- The true Coulomb multiplier applied to a Gibbs eigenket lies in the
original antisymmetric sector, for both physical ensembles. -/
theorem GibbsCell.wardCoulombKet_fermionic (B : GibbsCell M β l hl) (j : ℕ) :
    B.wardCoulombKet j ∈ FermionSpace (Λ.supercell l hl) (M.q*l^3) := by
  let u := (⟨B.ψ j,B.donorKets_fermionic j⟩ : FermionSpace (Λ.supercell l hl) (M.q*l^3))
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ u.property) (fermionKin_mem _ u (B.graph j))

end ThermalCrystals.PhysicalBoundary
