import ThermalCrystals.PhysicalSpectatorExchange
import ThermalCrystals.PhysicalSpectatorRelabel

/-! # A normalized fermionic donor has occupation at most one

The occupation of a single space-spin mode includes the sum over all particle
labels. Permutations identify all its labelled contributions. The two-tag
exchange square makes the off-diagonal terms in the signed permutation orbit
nonpositive. The estimate is independent of particle number and physical volume.
-/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace ThermalCrystals.PhysicalSpectator

private def signedPerm {n : ℕ} (S : Lattice) (σ : Equiv.Perm (Fin n)) (w : SpaceSpinL2 S n) :=
  ((Equiv.Perm.sign σ : ℤ) : ℂ) • fermionPerm S σ w

theorem sign_squared {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

private theorem signedPerm_mul {n : ℕ} (S : Lattice) (σ τ : Equiv.Perm (Fin n)) (w : SpaceSpinL2 S n) :
    signedPerm S (σ * τ) w = signedPerm S σ (signedPerm S τ w) := by
  simp [signedPerm, fermionPerm_mul, smul_smul]

private theorem signedPerm_inner {n : ℕ} (S : Lattice) (σ : Equiv.Perm (Fin n))
    (w v : SpaceSpinL2 S n) : inner ℂ (signedPerm S σ w) (signedPerm S σ v) = inner ℂ w v := by
  simp only [signedPerm, inner_smul_left, map_intCast, inner_smul_right, ← mul_assoc, sign_squared,
    one_mul, fermionPerm_unitary]

private theorem signedPerm_fermion {n : ℕ} {S : Lattice} {ψ : SpaceSpinL2 S n}
    (hψ : ψ ∈ FermionSpace S n) (σ : Equiv.Perm (Fin n)) : signedPerm S σ ψ = ψ := by
  rw [signedPerm, (mem_fermionSpace ψ).mp hψ σ, smul_smul, sign_squared, one_smul]

/-- Pauli's one-mode bound, with the physical particle count in front of the
squared labelled annihilation norm. The normalized fermionic annihilation
operator is the labelled contraction multiplied by the square root of that count. -/
theorem one_mode_occupation_le (S : Lattice) (n : ℕ)
    (u : Lp ℂ 2 (spaceSpinMeasure S)) (hu : ‖u‖ = 1) (ψ : SpaceSpinL2 S (n+1))
    (hψ : ψ ∈ FermionSpace S (n+1)) :
    (n+1 : ℕ) * ‖(tagInsertion S (0 : Fin (n+1)) u hu).toContinuousLinearMap.adjoint ψ‖^2 ≤ ‖ψ‖^2 := by
  classical
  let V := (tagInsertion S (0 : Fin (n+1)) u hu).toContinuousLinearMap
  let f := V.adjoint ψ
  let w := V f
  let p (i : Fin (n+1)) := Equiv.swap 0 i
  let v (i : Fin (n+1)) := signedPerm S (p i) w
  have fixed (σ : Equiv.Perm (Fin (n+1))) (h : σ 0 = 0) : signedPerm S σ w = w := by
    change ((Equiv.Perm.sign σ : ℤ) : ℂ) • (fermionPerm S σ (tagModeProjection S 0 u hu ψ)) = _
    rw [tagModeProjection_relabel S σ h, (mem_fermionSpace ψ).mp hψ σ, map_smul, smul_smul,
      sign_squared, one_smul]
    rfl
  have orbit (σ : Equiv.Perm (Fin (n+1))) : signedPerm S σ w = v (σ 0) := by
    have h := fixed ((p (σ 0)) * σ) (by simp [p])
    calc
      _ = signedPerm S (p (σ 0)) (signedPerm S ((p (σ 0)) * σ) w) := by
        rw [← signedPerm_mul]
        simp [p, ← mul_assoc]
      _ = _ := congrArg (signedPerm S (p (σ 0))) h
  have transport (σ : Equiv.Perm (Fin (n+1))) (i : Fin (n+1)) :
      signedPerm S σ (v i) = v (σ i) := by
    change signedPerm S σ (signedPerm S (p i) w) = _
    rw [← signedPerm_mul, orbit]
    simp [p]
  have origin : v 0 = w := by
    simp [v, p, signedPerm]
    exact fermionPerm_one w
  have normw : ‖w‖ = ‖f‖ := (tagInsertion S (0 : Fin (n+1)) u hu).norm_map f
  have normv (i : Fin (n+1)) : (inner ℂ (v i) (v i)).re = ‖f‖^2 := by
    rw [show inner ℂ (v i) (v i) = inner ℂ w w from signedPerm_inner S (p i) w w]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) w).trans (congrArg (·^2) normw)
  have paired (i : Fin (n+1)) : (inner ℂ (v i) ψ).re = ‖f‖^2 := by
    have hp := signedPerm_inner S (p i) w ψ
    rw [signedPerm_fermion hψ] at hp
    rw [hp]
    change (inner ℂ (V f) ψ).re = ‖f‖^2
    rw [← ContinuousLinearMap.adjoint_inner_right]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) f
  have cross₀ (k : Fin (n+1)) (hk : k ≠ 0) : (inner ℂ w (v k)).re ≤ 0 := by
    cases n with
    | zero => exact (hk (Fin.ext (by omega))).elim
    | succ n =>
        obtain ⟨j,rfl⟩ := Fin.exists_succ_eq.mpr hk
        change (inner ℂ w (((Equiv.Perm.sign (Equiv.swap 0 j.succ) : ℤ) : ℂ) •
          fermionPerm S (Equiv.swap 0 j.succ) w)).re ≤ 0
        rw [Equiv.Perm.sign_swap (Fin.succ_ne_zero j).symm]
        simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_smul,
          inner_neg_right, Complex.neg_re, neg_nonpos]
        change 0 ≤ (inner ℂ (tagInsertion S 0 u hu f) (fermionPerm S (Equiv.swap 0 j.succ) (tagInsertion S 0 u hu f))).re
        rw [tagInsertion_swap_inner S n j u hu f, Complex.ofReal_re]
        exact integral_nonneg (fun _ => sq_nonneg _)
  have cross (i j : Fin (n+1)) (hij : i ≠ j) : (inner ℂ (v i) (v j)).re ≤ 0 := by
    have h := signedPerm_inner S (p i) (v i) (v j)
    rw [transport, transport, show p i i = 0 from Equiv.swap_apply_right .., origin] at h
    have ne : p i j ≠ 0 := by
      rw [← show p i i = 0 from Equiv.swap_apply_right ..]
      exact (p i).injective.ne hij.symm
    rw [← h]
    exact cross₀ _ ne
  let Y := ∑ i, v i
  have self : ‖Y‖^2 ≤ (n+1 : ℕ) * ‖f‖^2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) Y]
    change (inner ℂ (∑ i, v i) (∑ j, v j)).re ≤ _
    simp only [sum_inner, inner_sum, Complex.re_sum]
    calc
      _ ≤ ∑ i : Fin (n+1), ∑ j : Fin (n+1), if i = j then ‖f‖^2 else 0 := by
        gcongr with i _ j _
        split_ifs with h
        · subst j; exact (normv _).le
        · exact cross _ _ (Ne.symm h)
      _ = _ := by simp
  have allPair : (inner ℂ Y ψ).re = (n+1 : ℕ) * ‖f‖^2 := by simp [Y, sum_inner, paired]
  have residual := sq_nonneg ‖Y - ψ‖
  rw [norm_sub_sq (𝕜 := ℂ)] at residual
  change 0 ≤ ‖Y‖^2 - 2 * (inner ℂ Y ψ).re + ‖ψ‖^2 at residual
  rw [allPair] at residual
  change (n+1 : ℕ) * ‖f‖^2 ≤ ‖ψ‖^2
  linarith

end ThermalCrystals.PhysicalSpectator
