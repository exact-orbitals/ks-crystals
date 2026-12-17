import ThermalCrystals.PhysicalSpectatorDamping
import ThermalCrystals.PhysicalSpectatorInsertMode

/-! # Continuous linear dependence of the physical transfer on the test orbital

A general probe is inserted with its physical L² norm. Projection onto the
alternating sector gives the adjoint of normalized annihilation on unit probes.
The resulting neutral transfer is complex linear on the whole space of probes.
-/

noncomputable section
set_option maxHeartbeats 300000
open MeasureTheory NormedSpace
open scoped InnerProductSpace
namespace ThermalCrystals.PhysicalSpectator

variable {S : Lattice} {n : ℕ}
private instance (S : Lattice) (n : ℕ) : SMulCommClass ℂ ℂ (FermionSpace S n) :=
  ⟨fun a b v => by rw [← mul_smul, mul_comm, mul_smul]⟩
private abbrev Mode (S : Lattice) := Lp ℂ 2 (spaceSpinMeasure S)
private instance (S : Lattice) (n : ℕ) : CompleteSpace (FermionSpace S n) :=
  (fermionSpace_isClosed S n).completeSpace_coe

/-- Creation by labelled insertion followed by the physical alternating projection. -/
def createMode (f : Mode S) : FermionSpace S n →L[ℂ] FermionSpace S (n+1) :=
  (Real.sqrt (n+1) : ℂ) • (FermionSpace S (n+1)).orthogonalProjectionOnto.comp
    ((insertMode S n f).comp (FermionSpace S n).subtypeL)

theorem createMode_unit (f : Mode S) (hf : ‖f‖ = 1) :
    createMode (n := n) f = (annihilate S n f hf).adjoint := by
  have ne := norm_ne_zero_iff.mp (hf.trans_ne one_ne_zero)
  have id : insertMode S n f = (tagInsertion S 0 f hf).toContinuousLinearMap := by
    simp [insertMode, ne, hf, normalize_eq_self_of_norm_eq_one hf]
  ext1 z
  apply ext_inner_left ℂ
  intro ψ
  change inner ℂ ψ.val ((Real.sqrt (n+1) : ℂ) • ((FermionSpace S (n+1)).orthogonalProjectionOnto (insertMode S n f z.val)).val) = _
  rw [inner_smul_right (𝕜 := ℂ)]
  change (Real.sqrt (n+1) : ℂ) * inner ℂ ψ ((FermionSpace S (n+1)).orthogonalProjectionOnto (insertMode S n f z.val)) = _
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, id,
    ContinuousLinearMap.adjoint_inner_right]
  change _ = inner ℂ ((Real.sqrt (n+1) : ℂ) • (tagInsertion S (0 : Fin (n+1)) f hf).toContinuousLinearMap.adjoint ψ.val) z.val
  rw [inner_smul_left (𝕜 := ℂ), Complex.conj_ofReal, ContinuousLinearMap.adjoint_inner_left]

private theorem created_add (f g : Mode S) : createMode (n := n) (f+g) = createMode f + createMode g := by
  ext1 z
  simp [createMode, insertMode_add, smul_add]

private theorem created_smul (c : ℂ) (f : Mode S) : createMode (n := n) (c • f) = c • createMode f := by
  ext1 z
  simp [createMode, insertMode_smul, smul_comm c]

theorem createMode_norm_le (f : Mode S) : ‖createMode (n := n) f‖ ≤ ‖f‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f)
  intro z
  by_cases hf : f = 0
  · subst f
    change ‖(Real.sqrt (n+1) : ℂ) • (((FermionSpace S (n+1)).orthogonalProjectionOnto (insertMode S n 0 z.val)).val)‖ ≤ ‖(0 : Mode S)‖ * ‖z‖
    simp [insertMode]
  · let u := normalize f
    have hu := norm_normalize hf
    have scale : (‖f‖ : ℂ) • u = f := norm_smul_normalize f
    have sc : createMode (n := n) f z = (‖f‖ : ℂ) • (annihilate S n u hu).adjoint z := by
      calc
        _ = createMode (n := n) ((‖f‖ : ℂ) • u) z := congrArg (fun t => createMode t z) scale.symm
        _ = _ := by rw [created_smul,createMode_unit u hu]; rfl
    rw [sc]
    change ‖(‖f‖ : ℂ) • ((annihilate S n u hu).adjoint z).val‖ ≤ _
    have scalar : ‖(‖f‖ : ℂ)‖ = ‖f‖ := (Complex.norm_real _).trans (Real.norm_of_nonneg (norm_nonneg f))
    rw [norm_smul (‖f‖ : ℂ) ((annihilate S n u hu).adjoint z).val,scalar]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg f)
    apply ((annihilate S n u hu).adjoint.le_opNorm z).trans
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact (mul_le_mul_of_nonneg_right (annihilate_norm_le ..) (norm_nonneg z)).trans_eq (one_mul _)

/-- The actual neutral replacement for every probe, using the same donor and spectator operator. -/
def probeTransfer (S : Lattice) (n : ℕ) (u : Mode S) (hu : ‖u‖ = 1)
    (J : FermionSpace S n →L[ℂ] FermionSpace S n) (f : Mode S) :
    FermionSpace S (n+1) →L[ℂ] FermionSpace S (n+1) :=
  (createMode f).comp (J.comp (annihilate S n u hu))

theorem probeTransfer_unit (f u : Mode S) (hf : ‖f‖ = 1) (hu : ‖u‖ = 1)
    (J : FermionSpace S n →L[ℂ] FermionSpace S n) :
    probeTransfer S n u hu J f = neutralTransfer S n f u hf hu J := by
  unfold probeTransfer
  rw [createMode_unit f hf]
  rfl

theorem probeTransfer_norm_le (u : Mode S) (hu : ‖u‖ = 1) (J : FermionSpace S n →L[ℂ] FermionSpace S n)
    (f : Mode S) : ‖probeTransfer S n u hu J f‖ ≤ ‖J‖*‖f‖ := by
  change ‖(createMode f).comp (J.comp (annihilate S n u hu))‖ ≤ _
  calc
    _ ≤ ‖createMode (n := n) f‖ * (‖J‖ * ‖annihilate S n u hu‖) := (ContinuousLinearMap.opNorm_comp_le ..).trans
      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le ..) (norm_nonneg _))
    _ ≤ ‖f‖ * (‖J‖ * 1) := mul_le_mul (createMode_norm_le f)
      (mul_le_mul_of_nonneg_left (annihilate_norm_le ..) (norm_nonneg J)) (by positivity) (norm_nonneg f)
    _ = ‖J‖ * ‖f‖ := by ring

/-- At every input column the map from the entire physical probe space is complex linear and bounded. -/
def probeColumn (S : Lattice) (n : ℕ) (u : Mode S) (hu : ‖u‖ = 1)
    (J : FermionSpace S n →L[ℂ] FermionSpace S n) (ψ : FermionSpace S (n+1)) : Mode S →L[ℂ] FermionSpace S (n+1) :=
  let T : Mode S →ₗ[ℂ] FermionSpace S (n+1) := {
    toFun := fun f => probeTransfer S n u hu J f ψ
    map_add' := fun f g => by simp [probeTransfer,created_add]
    map_smul' := fun c f => by simp [probeTransfer,created_smul] }
  T.mkContinuous (‖J‖*‖ψ‖) (fun f => by
    exact ((probeTransfer S n u hu J f).le_opNorm ψ).trans ((mul_le_mul_of_nonneg_right
      (probeTransfer_norm_le u hu J f) (norm_nonneg ψ)).trans_eq (by ring)))

end ThermalCrystals.PhysicalSpectator
