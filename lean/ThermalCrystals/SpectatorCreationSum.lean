module

public import ThermalCrystals.SpectatorTransferLinear

/-!
# The creation operator as a sum over the electrons

If a state is antisymmetric in all electrons except the inserted one, then its projection to the
antisymmetric states is the average over the possible labels of the inserted electron. -/

@[expose] public noncomputable section
open MeasureTheory NormedSpace
open scoped InnerProductSpace
namespace ThermalCrystals.Spectator
/-- A permutation of the electrons times its sign. -/
def signedRelabel (S : Lattice) {N : ℕ} (σ : Equiv.Perm (Fin N)) (w : SpaceSpinL2 S N) :=
  permSign σ • fermionPerm S σ w

theorem signedRelabel_mul (S : Lattice) {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (w : SpaceSpinL2 S n) :
    signedRelabel S (σ*τ) w = signedRelabel S σ (signedRelabel S τ w) := by
  simp [signedRelabel,permSign,fermionPerm_mul,smul_smul]

theorem signedRelabel_inner (S : Lattice) {n : ℕ} (σ : Equiv.Perm (Fin n)) (v w : SpaceSpinL2 S n) :
    inner ℂ (signedRelabel S σ v) (signedRelabel S σ w) = inner ℂ v w := by
  simp only [signedRelabel,inner_smul_left,inner_smul_right,map_intCast,← mul_assoc,permSign_mul_self,one_mul,fermionPerm_unitary]

theorem signedRelabel_fixed (S : Lattice) {n : ℕ} (z : FermionSpace S n) (σ : Equiv.Perm (Fin n)) :
    signedRelabel S σ z.val = z.val := by
  rw [signedRelabel,(mem_fermionSpace _).mp z.property σ,smul_smul,permSign_mul_self,one_smul]

theorem inserted_stabilizer (S : Lattice) {n : ℕ} (f : SpinOrbital S) (z : FermionSpace S n)
    (σ : Equiv.Perm (Fin (n+1))) (hs : σ 0 = 0) : signedRelabel S σ (insertMode S n f z.val) = insertMode S n f z.val := by
  by_cases hf : f = 0
  · subst f
    simp [insertMode,signedRelabel]
  let τ := (Equiv.Perm.decomposeFin σ).2
  have repr : Equiv.Perm.decomposeFin.symm ((0 : Fin (n+1)),τ) = σ := by
    have entry : (Equiv.Perm.decomposeFin σ).1 = σ 0 := by
      conv_rhs => rw [← Equiv.Perm.decomposeFin.symm_apply_apply σ]
      exact (Equiv.Perm.decomposeFin_symm_apply_zero _ _).symm
    rw [← hs, ← entry]
    exact Equiv.Perm.decomposeFin.symm_apply_apply σ
  have sign : permSign σ = permSign τ := by rw [← repr]; simp [permSign]
  simp only [insertMode,dite_eq_right hf,smul_apply,LinearIsometry.coe_toContinuousLinearMap,
    signedRelabel,map_smul,← repr,tagInsertion_relabel]
  rw [repr,sign,(mem_fermionSpace _).mp z.property τ,map_smul,smul_comm (permSign τ) (‖f‖ : ℂ)]
  congr 1
  rw [smul_smul,permSign_mul_self,one_smul]

theorem signedRelabel_insertion (S : Lattice) {n : ℕ} (f : SpinOrbital S) (z : FermionSpace S n)
    (σ : Equiv.Perm (Fin (n+1))) :
    signedRelabel S σ (insertMode S n f z.val) = signedRelabel S (Equiv.swap 0 (σ 0)) (insertMode S n f z.val) := by
  let τ := Equiv.swap 0 (σ 0)
  have h := inserted_stabilizer S f z (τ*σ) (by simp [τ])
  calc
    _ = signedRelabel S τ (signedRelabel S (τ*σ) (insertMode S n f z.val)) := by
      rw [← signedRelabel_mul]; simp [τ,← mul_assoc]
    _ = _ := congrArg (signedRelabel S τ) h

theorem insertion_projection_sum (S : Lattice) {n : ℕ} (f : SpinOrbital S) (z : FermionSpace S n) :
    ((FermionSpace S (n+1)).orthogonalProjectionOnto (insertMode S n f z.val)).val =
      ((n+1 : ℂ)⁻¹) • ∑ i : Fin (n+1), signedRelabel S (Equiv.swap 0 i) (insertMode S n f z.val) := by
  classical
  let w := insertMode S n f z.val
  let T i := signedRelabel S (Equiv.swap 0 i) w
  let A := ((n+1 : ℂ)⁻¹) • ∑ i : Fin (n+1), T i
  have transit (σ : Equiv.Perm (Fin (n+1))) (i : Fin (n+1)) : signedRelabel S σ (T i) = T (σ i) := by
    change signedRelabel S σ (signedRelabel S (Equiv.swap 0 i) w) = _
    rw [← signedRelabel_mul,signedRelabel_insertion S f z]
    simp [T,w]
  have alt : A ∈ FermionSpace S (n+1) := by
    apply (mem_fermionSpace _).mpr
    intro σ
    have invariant : signedRelabel S σ A = A := by
      change permSign σ • fermionPerm S σ (_ • ∑ i, T i) = _
      rw [map_smul,smul_comm (permSign σ),map_sum,Finset.smul_sum]
      change _ • (∑ i, signedRelabel S σ (T i)) = _
      simp_rw [transit]
      rw [Equiv.sum_comp σ]
    have eqn := congrArg (permSign σ • ·) invariant
    simpa only [signedRelabel,smul_smul,permSign_mul_self,one_smul] using eqn
  let a : FermionSpace S (n+1) := ⟨A,alt⟩
  have eqn : (FermionSpace S (n+1)).orthogonalProjectionOnto w = a := by
    apply ext_inner_left ℂ
    intro ψ
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    change inner ℂ ψ.val w = inner ℂ ψ.val A
    have pair (i : Fin (n+1)) : inner ℂ ψ.val (T i) = inner ℂ ψ.val w := by
      have h := signedRelabel_inner S (Equiv.swap 0 i) ψ.val w
      rw [signedRelabel_fixed] at h
      exact h
    change _ = inner ℂ ψ.val ((n+1 : ℂ)⁻¹ • ∑ i, T i)
    rw [inner_smul_right,inner_sum]
    simp only [pair,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    rw [← mul_assoc,inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n),one_mul]
  exact congrArg Subtype.val eqn

end ThermalCrystals.Spectator
