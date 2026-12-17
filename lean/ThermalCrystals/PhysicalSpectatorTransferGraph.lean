import ThermalCrystals.PhysicalSpectatorProjectionGraph
import ThermalCrystals.PhysicalSpectatorInsertionGraph
import ThermalCrystals.PhysicalSpectatorGibbsReadout
import ThermalCrystals.PhysicalSpectatorGraph

/-! # Kinetic graph of the actual number-preserving physical transfer

The physical square-root particle factors, both one-body Laplacians, the
spectator multiplier derivatives, and the final antisymmetric projection all
occur in the same identity on the H² configuration domain.
-/

noncomputable section
open MeasureTheory
namespace ThermalCrystals.PhysicalSpectator
open GateKinetic
private abbrev Mode (S : Lattice) := Lp ℂ 2 (spaceSpinMeasure S)
private instance (S : Lattice) (n : ℕ) : CompleteSpace (FermionSpace S n) :=
  (fermionSpace_isClosed S n).completeSpace_coe

private theorem graph_smul (S : Lattice) {N : ℕ} (c : ℂ) (v : SpaceSpinL2 S N) (hv : sectorMemH2 S v) :
    ∃ d : sectorMemH2 S (c • v), sectorKinOp S (c • v) d = c • sectorKinOp S v hv := by
  apply graph_of_coeff
  intro s k
  have eqn (w : SpaceSpinL2 S N) : sectorCoeff S (c • w) s k = c * sectorCoeff S w s k := inner_smul_right ..
  rw [eqn,eqn,sectorCoeff_kinOp,mul_left_comm]

theorem createMode_graph (S : Lattice) {n : ℕ} (f : Mode S) (hf : sectorMemH2 S (oneElectron S f))
    (φ : FermionSpace S n) (hφ : sectorMemH2 S φ.val) :
    ∃ hv : sectorMemH2 S (createMode f φ).val, sectorKinOp S (createMode f φ).val hv =
      (Real.sqrt (n+1) : ℂ) • ((FermionSpace S (n+1)).orthogonalProjectionOnto
        (insertMode S n (probeKinOp S f hf) φ.val + insertMode S n f (sectorKinOp S φ.val hφ))).val := by
  obtain ⟨h₁,e₁⟩ := insertMode_graph S f hf φ.val hφ
  obtain ⟨h₂,e₂⟩ := fermionProjection_graph S _ h₁
  obtain ⟨h₃,e₃⟩ := graph_smul S (Real.sqrt (n+1) : ℂ) _ h₂
  exact ⟨h₃,e₃.trans (by rw [e₂,e₁])⟩

theorem createMode_adjoint_graph (S : Lattice) {n : ℕ} (u : Mode S) (hu : sectorMemH2 S (oneElectron S u))
    (ψ : FermionSpace S (n+1)) (hψ : sectorMemH2 S ψ.val) :
    ∃ hv : sectorMemH2 S ((createMode u).adjoint ψ).val, sectorKinOp S ((createMode u).adjoint ψ).val hv =
      (Real.sqrt (n+1) : ℂ) • ((insertMode S n u).adjoint (sectorKinOp S ψ.val hψ) -
        (insertMode S n (probeKinOp S u hu)).adjoint ψ.val) := by
  rw [createMode_adjoint_val]
  obtain ⟨h₁,e₁⟩ := removeMode_graph S u hu ψ.val hψ
  obtain ⟨h₂,e₂⟩ := graph_smul S (Real.sqrt (n+1) : ℂ) _ h₁
  exact ⟨h₂,e₂.trans (by rw [e₁])⟩

set_option maxHeartbeats 1500000 in
/-- Exact kinetic product rule on the same physical fermion transfer that
enters the Gibbs columns. The last term differentiates the removed donor. -/
theorem dampedTransfer_kinetic_graph (S : Lattice) {n : ℕ} (f u : Mode S) (hu : ‖u‖ = 1)
    (hf : sectorMemH2 S (oneElectron S f)) (hku : sectorMemH2 S (oneElectron S u))
    (g : WardPilot.Profile S) {ε : ℝ} (hε : 0 ≤ ε) {h : Phys → ℝ} (hh : Measurable h)
    {pos : Cell → Phys} (hp : Measurable pos) (profile : ∀ x, g.val x = h (pos x))
    (ψ : FermionSpace S (n+1)) (hψ : sectorMemH2 S ψ.val) :
    let z := annihilate S n u hu ψ
    let J := sectorDamping S n hε hh hp
    let v := probeTransfer S n u hu J f ψ
    let c := (Real.sqrt (n+1) : ℂ)
    ∃ hv : sectorMemH2 S v.val, sectorKinOp S v.val hv =
      (probeTransfer S n u hu J (probeKinOp S f hf) ψ).val +
        c • ((FermionSpace S (n+1)).orthogonalProjectionOnto (insertMode S n f
          (mult S (periodicDamping ε g) (c • ((insertMode S n u).adjoint (sectorKinOp S ψ.val hψ) -
             (insertMode S n (probeKinOp S u hku)).adjoint ψ.val)) +
           correction S (periodicDampingDerivatives ε g) z.val))).val := by
  intro z J v c
  have same : (createMode u).adjoint = annihilate S n u hu := by
    rw [createMode_unit u hu,ContinuousLinearMap.adjoint_adjoint]
  have hz := createMode_adjoint_graph S u hku ψ hψ
  rw [same] at hz
  obtain ⟨dz,ez⟩ := hz
  obtain ⟨dj,ej⟩ := sectorDamping_graph g hε hh hp profile z dz
  obtain ⟨dv,ev⟩ := createMode_graph S f hf (J z) dj
  refine ⟨dv,ev.trans ?_⟩
  change c • ((FermionSpace S (n+1)).orthogonalProjectionOnto (_ + insertMode S n f (sectorKinOp S (J z).val dj))).val = _
  rw [map_add,Submodule.coe_add,smul_add]
  congr 1
  change c • ((FermionSpace S (n+1)).orthogonalProjectionOnto (insertMode S n f (sectorKinOp S (J z).val dj))).val = _
  have eJ : sectorKinOp S (J z).val dj = mult S (periodicDamping ε g) (sectorKinOp S z.val dz) +
      correction S (periodicDampingDerivatives ε g) z.val := ej
  rw [eJ,show sectorKinOp S z.val dz = _ from ez]

end ThermalCrystals.PhysicalSpectator
