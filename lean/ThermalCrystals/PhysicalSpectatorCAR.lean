import ThermalCrystals.PhysicalSpectatorSwapContraction
import ThermalCrystals.PhysicalSpectatorCreationSum

/-! # Mixed physical CAR in paired creation matrix elements

The scalar term contains the actual space-spin inner product. The exchange
term contains the two actual reversed annihilators with the physical particle
normalization. Neither term uses an auxiliary basis or chosen trace convention.
-/

noncomputable section
set_option maxHeartbeats 1400000
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.PhysicalSpectator
private abbrev Mode (S : Lattice) := Lp ℂ 2 (spaceSpinMeasure S)
private instance (S : Lattice) (n : ℕ) : CompleteSpace (FermionSpace S n) :=
  (fermionSpace_isClosed S n).completeSpace_coe

private theorem exchanged_pair (S : Lattice) {n : ℕ} (f g : Mode S) (z v : FermionSpace S (n+1))
    (i : Fin (n+1)) :
    inner ℂ (insertMode S (n+1) f z.val) (signedRelabel S (Equiv.swap 0 i.succ) (insertMode S (n+1) g v.val)) =
      -inner ℂ ((insertMode S n g).adjoint z.val) ((insertMode S n f).adjoint v.val) := by
  let τ := Equiv.swap (1 : Fin (n+2)) i.succ
  let V := insertMode S (n+1) f z.val
  let W := insertMode S (n+1) g v.val
  have zero : τ 0 = 0 := Equiv.swap_apply_of_ne_of_ne Fin.zero_ne_one (Fin.succ_ne_zero i).symm
  have conj : signedRelabel S τ (signedRelabel S (Equiv.swap 0 1) W) =
      signedRelabel S (Equiv.swap 0 i.succ) W := by
    rw [← signedRelabel_mul,Equiv.mul_swap_eq_swap_mul,zero,show τ 1 = i.succ from Equiv.swap_apply_left ..,
      signedRelabel_mul,inserted_stabilizer S g v τ zero]
  have eqn := signedRelabel_inner S τ V (signedRelabel S (Equiv.swap 0 1) W)
  rw [inserted_stabilizer S f z τ zero,conj] at eqn
  rw [eqn]
  change inner ℂ V (((Equiv.Perm.sign (Equiv.swap (0 : Fin (n+2)) 1) : ℤ) : ℂ) •
    fermionPerm S (Equiv.swap 0 1) W) = _
  rw [Equiv.Perm.sign_swap Fin.zero_ne_one]
  simp only [Units.val_neg,Units.val_one,Int.cast_neg,Int.cast_one,neg_one_smul,inner_neg_right]
  change -inner ℂ (insertMode S (n+1) f z.val) (fermionPerm S (Equiv.swap 0 1) (insertMode S (n+1) g v.val)) = _
  rw [← ContinuousLinearMap.adjoint_inner_right,swap_remove_insert,← ContinuousLinearMap.adjoint_inner_left]

/-- The actual normalized creation/annihilation anticommutator read on any
two physical spectator kets, including different, complex probe orbitals. -/
theorem mixed_creation_inner (S : Lattice) {n : ℕ} (f g : Mode S) (z v : FermionSpace S (n+1)) :
    inner ℂ (createMode f z) (createMode g v) =
      inner ℂ f g * inner ℂ z v - inner ℂ ((createMode g).adjoint z) ((createMode f).adjoint v) := by
  classical
  let P := (FermionSpace S (n+2)).orthogonalProjectionOnto
  let V := insertMode S (n+1) f z.val
  let W := insertMode S (n+1) g v.val
  let c : ℂ := Real.sqrt ((n:ℝ)+1+1)
  let d : ℂ := Real.sqrt ((n:ℝ)+1)
  have cc : c*c = (n:ℂ)+1+1 := by
    dsimp [c]; rw [← Complex.ofReal_mul,← sq,Real.sq_sqrt (by positivity)]; push_cast; rfl
  have dd : d*d = (n:ℂ)+1 := by
    dsimp [d]; rw [← Complex.ofReal_mul,← sq,Real.sq_sqrt (by positivity)]; push_cast; rfl
  have lhs : inner ℂ (createMode f z) (createMode g v) = (c*c) * inner ℂ V (P W).val := by
    change inner ℂ ((Real.sqrt ((n+1:ℕ)+1) : ℂ) • (P V).val) ((Real.sqrt ((n+1:ℕ)+1) : ℂ) • (P W).val) = _
    rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal,← mul_assoc]
    have h := (FermionSpace S (n+2)).inner_orthogonalProjectionOnto_eq_of_mem_right (P W) V
    change inner ℂ (P V).val (P W).val = inner ℂ V (P W).val at h
    simp only [Nat.cast_add,Nat.cast_one,h,c]
  have rhs : inner ℂ ((createMode g).adjoint z) ((createMode f).adjoint v) =
      (d*d) * inner ℂ ((insertMode S n g).adjoint z.val) ((insertMode S n f).adjoint v.val) := by
    change inner ℂ ((createMode g).adjoint z).val ((createMode f).adjoint v).val = _
    rw [createMode_adjoint_val,createMode_adjoint_val,inner_smul_left,inner_smul_right,Complex.conj_ofReal,← mul_assoc]
  rw [lhs,rhs]
  have proj := insertion_projection_slots S g v
  change (P W).val = _ at proj
  rw [proj,inner_smul_right,inner_sum,Fin.sum_univ_succ]
  have origin : inner ℂ V (signedRelabel S (Equiv.swap 0 0) W) = inner ℂ f g * inner ℂ z v := by
    change inner ℂ V (signedRelabel S _ (insertMode S (n+1) g v.val)) = _
    rw [inserted_stabilizer S g v _ (by simp)]
    exact insertMode_inner S f g z.val v.val
  have rest (i : Fin (n+1)) := exchanged_pair S f g z v i
  dsimp only [V,W] at origin ⊢
  simp only [origin,rest,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
    cc,dd,← mul_assoc]
  rw [mul_inv_cancel₀ (by exact_mod_cast Nat.succ_ne_zero (n+1)),one_mul]
  ring

/-- Exact one-mode canonical anticommutation identity. -/
theorem one_mode_car_norm (S : Lattice) {n : ℕ} (f : Mode S) (z : FermionSpace S (n+1)) :
    ‖createMode f z‖^2 + ‖(createMode f).adjoint z‖^2 = ‖f‖^2 * ‖z‖^2 := by
  have eqn := mixed_creation_inner S f f z z
  change inner ℂ (createMode f z).val (createMode f z).val = inner ℂ f f * inner ℂ z.val z.val -
    inner ℂ ((createMode f).adjoint z).val ((createMode f).adjoint z).val at eqn
  simp only [inner_self_eq_norm_sq_to_K] at eqn
  change (Complex.ofReal ‖createMode f z‖)^2 = (Complex.ofReal ‖f‖)^2 * (Complex.ofReal ‖z‖)^2 -
    (Complex.ofReal ‖(createMode f).adjoint z‖)^2 at eqn
  simp only [← Complex.ofReal_pow,← Complex.ofReal_mul,← Complex.ofReal_sub] at eqn
  linarith [Complex.ofReal_injective eqn]

end ThermalCrystals.PhysicalSpectator
