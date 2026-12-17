import ThermalCrystals.SharedTaggedHessianGateTransfer
import ThermalCrystals.PhysicalSpectatorFixedSpin

/-! The localized replacement acts inside each allowed physical trace.
Both input and output orbitals occupy the same physical spin channel. -/
noncomputable section
open MeasureTheory NormedSpace
set_option maxHeartbeats 700000
open scoped InnerProductSpace
namespace ThermalCrystals.PhysicalSpectator
open PhysicalBoundary
private abbrev Mode (S : Lattice) := Lp ℂ 2 (spaceSpinMeasure S)
private instance (site : Lattice) (n : ℕ) : CompleteSpace (FermionSpace site n) :=
  (fermionSpace_isClosed site n).completeSpace_coe

private instance (S : Lattice) (n : ℕ) : SMulCommClass ℂ ℂ (FermionSpace S n) :=
  ⟨fun a b v => by rw [←mul_smul,mul_comm,mul_smul]⟩

private theorem creation_scalar (S : Lattice) {n : ℕ} (c : ℂ) (f : Mode S) :
    createMode (n:=n) (c • f) = c • createMode f := by
  ext1 z
  simp [createMode,insertMode_smul,smul_comm c]

def taggedReplacement (S : Lattice) (f g : Mode S) : (N : ℕ) → (FermionSpace S N →L[ℂ] FermionSpace S N)
  | 0 => 0
  | n+1 => (createMode g).comp (createMode (n:=n) f).adjoint

private theorem undamped_id (S : Lattice) (n : ℕ) :
    sectorDamping S n (ε:=0) le_rfl (h:=fun _ => 0) measurable_const (pos:=fun _ => 0) measurable_const =
      ContinuousLinearMap.id ℂ (FermionSpace S n) := by
  ext1 v
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [sectorDamping_ae S (ε:=0) le_rfl (h:=fun _ => 0) measurable_const (pos:=fun _ => 0) measurable_const v] with q hq
  simpa [spectatorWeight] using hq

set_option synthInstance.maxHeartbeats 400000 in
theorem taggedReplacement_trace (S : Lattice) {N : ℕ} (τ : SpinTrace N) (s : Fin 2) (f g : Mode S)
    (unit : ‖g‖=1) (hs : modeSpin s f) (gs : modeSpin s g) (u : FermionSpace S N) (hu : u.val∈τ.space S) :
    (taggedReplacement S f g N u).val∈τ.space S := by
  cases N with
  | zero => simp [taggedReplacement]
  | succ n =>
    cases τ with
    | full => exact (taggedReplacement S f g _ u).property
    | fixed k =>
      change (createMode g ((createMode f).adjoint u)).val ∈ SpinSector S _ k
      by_cases hz : f=0
      · subst f
        have zero : createMode (n:=n) (0 : Mode S) = 0 := by
          ext1 z; simp [createMode, insertMode]
        rw [zero,map_zero,zero_apply,map_zero,Submodule.coe_zero]
        exact (SpinSector S (n+1) k).zero_mem
      have hf : ‖normalize f‖=1 := norm_normalize hz
      have sh : modeSpin s (normalize f) := by
        filter_upwards [hs,Lp.coeFn_smul (‖f‖⁻¹) f] with t h eqn ht
        change (‖f‖⁻¹ • f) t = 0
        rw [eqn]
        change ‖f‖⁻¹ • f t = 0
        rw [h ht,smul_zero]
      have h := dampedTransfer_all_spinSectors s g (normalize f) unit hf gs sh
        (ε:=0) le_rfl (h:=fun _ => 0) measurable_const (pos:=fun _ => 0) measurable_const k u hu
      rw [undamped_id] at h
      have c : createMode (n:=n) f = (‖f‖:ℂ) • createMode (normalize f) := by
        have scale : (‖f‖:ℂ) • normalize f = f := norm_smul_normalize f
        exact (congrArg (fun b : Mode S => createMode (n:=n) b) scale.symm).trans (creation_scalar S _ _)
      rw [c,ContinuousLinearMap.adjoint.map_smulₛₗ,smul_apply,map_smul,
        Submodule.coe_smul_of_tower,Complex.conj_ofReal]
      apply Submodule.smul_mem
      rwa [createMode_unit g unit,createMode_unit (normalize f) hf,ContinuousLinearMap.adjoint_adjoint]

theorem countMultiplier_trace (S : Lattice) {N : ℕ} (τ : SpinTrace N) (χ : C(Cell,ℝ)) (F : C(ℝ,ℝ))
    (u : FermionSpace S N) (hu : u.val∈τ.space S) : (countMultiplier S N χ F u).val ∈ τ.space S := by
  cases τ with
  | full => exact (countMultiplier S N χ F u).property
  | fixed k =>
    apply (mem_spinSector _ _).mpr
    refine ⟨(countMultiplier S N χ F u).property,?_⟩
    filter_upwards [countMultiplier_ae S χ F u,((mem_spinSector _ _).mp hu).2] with q h₁ h₂ ne
    rw [h₁,h₂ ne,mul_zero]

end ThermalCrystals.PhysicalSpectator
