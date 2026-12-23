module

public import ThermalCrystals.SpectatorExchange
public import ThermalCrystals.SpectatorRelabel

/-!
# The occupation of a normalized orbital is at most one

The cross terms between different electrons are nonpositive, by antisymmetry and the exchange
identity `tagInsertion_swap_inner`. -/

@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace ThermalCrystals.Spectator

/-- A permutation of the electrons multiplied by its sign. -/
private def signedPerm {n : ℕ} (S : Lattice) (σ : Equiv.Perm (Fin n)) (w : SpaceSpinL2 S n) :=
  ((Equiv.Perm.sign σ : ℤ) : ℂ) • fermionPerm S σ w

private theorem signedPerm_mul {n : ℕ} (S : Lattice) (σ τ : Equiv.Perm (Fin n)) (w : SpaceSpinL2 S n) :
    signedPerm S (σ * τ) w = signedPerm S σ (signedPerm S τ w) := by
  simp [signedPerm, fermionPerm_mul, smul_smul]

private theorem signedPerm_inner {n : ℕ} (S : Lattice) (σ : Equiv.Perm (Fin n))
    (w v : SpaceSpinL2 S n) : inner ℂ (signedPerm S σ w) (signedPerm S σ v) = inner ℂ w v := by
  simp only [signedPerm, inner_smul_left, map_intCast, inner_smul_right, ← mul_assoc, permSign_mul_self,
    one_mul, fermionPerm_unitary]

/-- Antisymmetry under the permutations that move only electrons in the set `T`. -/
def AntisymmetricOn (S : Lattice) {n : ℕ} (T : Finset (Fin n)) (ψ : SpaceSpinL2 S n) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), (∀ i ∉ T, σ i = i) →
    fermionPerm S σ ψ = ((Equiv.Perm.sign σ : ℤ) : ℂ) • ψ

private theorem signedPerm_antisymmetric {n : ℕ} {S : Lattice} {T : Finset (Fin n)}
    {ψ : SpaceSpinL2 S n} (hψ : AntisymmetricOn S T ψ) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i ∉ T, σ i = i) : signedPerm S σ ψ = ψ := by
  rw [signedPerm, hψ σ hσ, smul_smul, permSign_mul_self, one_smul]

/-- **Pauli's bound.** For a state antisymmetric in the electrons of a set `T` that contains
electron `0`, the number of electrons in `T` times the squared norm of the contraction of electron
`0` with a normalized orbital is at most the squared norm of the state. -/
theorem card_mul_contraction_le (S : Lattice) (n : ℕ)
    (u : Lp ℂ 2 (spaceSpinMeasure S)) (hu : ‖u‖ = 1) {T : Finset (Fin (n+1))} (hT : 0 ∈ T)
    {ψ : SpaceSpinL2 S (n+1)} (hψ : AntisymmetricOn S T ψ) :
    (T.card : ℝ) * ‖(tagInsertion S (0 : Fin (n+1)) u hu).toContinuousLinearMap.adjoint ψ‖^2 ≤
      ‖ψ‖^2 := by
  classical
  let V := (tagInsertion S (0 : Fin (n+1)) u hu).toContinuousLinearMap
  let f := V.adjoint ψ
  let w := V f
  let p (i : Fin (n+1)) := Equiv.swap 0 i
  let v (i : Fin (n+1)) := signedPerm S (p i) w
  have pT {i : Fin (n+1)} (hi : i ∈ T) : ∀ c ∉ T, p i c = c := fun c hc =>
    Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hT hc).symm (ne_of_mem_of_not_mem hi hc).symm
  have fixed (σ : Equiv.Perm (Fin (n+1))) (h : σ 0 = 0) (hσ : ∀ i ∉ T, σ i = i) :
      signedPerm S σ w = w := by
    change ((Equiv.Perm.sign σ : ℤ) : ℂ) • (fermionPerm S σ (tagModeProjection S 0 u hu ψ)) = _
    rw [tagModeProjection_relabel S σ h, hψ σ hσ, map_smul, smul_smul, permSign_mul_self, one_smul]
    rfl
  have orbit (σ : Equiv.Perm (Fin (n+1))) (hσ : ∀ i ∉ T, σ i = i) : signedPerm S σ w = v (σ 0) := by
    have s0 : σ 0 ∈ T := by
      by_contra h
      exact h (by rwa [σ.injective (hσ _ h)])
    have h := fixed ((p (σ 0)) * σ) (by simp [p])
      (fun i hi => by rw [Equiv.Perm.mul_apply, hσ i hi, pT s0 i hi])
    calc
      _ = signedPerm S (p (σ 0)) (signedPerm S ((p (σ 0)) * σ) w) := by
        rw [← signedPerm_mul]
        simp [p, ← mul_assoc]
      _ = _ := congrArg (signedPerm S (p (σ 0))) h
  have transport (σ : Equiv.Perm (Fin (n+1))) (hσ : ∀ i ∉ T, σ i = i) {i : Fin (n+1)} (hi : i ∈ T) :
      signedPerm S σ (v i) = v (σ i) := by
    change signedPerm S σ (signedPerm S (p i) w) = _
    rw [← signedPerm_mul, orbit _ (fun j hj => by rw [Equiv.Perm.mul_apply, pT hi j hj, hσ j hj])]
    simp [p]
  have origin : v 0 = w := by
    simp [v, p, signedPerm]
    exact fermionPerm_one w
  have normw : ‖w‖ = ‖f‖ := (tagInsertion S (0 : Fin (n+1)) u hu).norm_map f
  have normv (i : Fin (n+1)) : (inner ℂ (v i) (v i)).re = ‖f‖^2 := by
    rw [show inner ℂ (v i) (v i) = inner ℂ w w from signedPerm_inner S (p i) w w]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) w).trans (congrArg (·^2) normw)
  have paired (i : Fin (n+1)) (hi : i ∈ T) : (inner ℂ (v i) ψ).re = ‖f‖^2 := by
    have hp := signedPerm_inner S (p i) w ψ
    rw [signedPerm_antisymmetric hψ _ (pT hi)] at hp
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
  have cross {i j : Fin (n+1)} (hi : i ∈ T) (hj : j ∈ T) (hij : i ≠ j) :
      (inner ℂ (v i) (v j)).re ≤ 0 := by
    have h := signedPerm_inner S (p i) (v i) (v j)
    rw [transport _ (pT hi) hi, transport _ (pT hi) hj,
      show p i i = 0 from Equiv.swap_apply_right .., origin] at h
    have ne : p i j ≠ 0 := by
      rw [← show p i i = 0 from Equiv.swap_apply_right ..]
      exact (p i).injective.ne hij.symm
    rw [← h]
    exact cross₀ _ ne
  let Y := ∑ i ∈ T, v i
  have self : ‖Y‖^2 ≤ T.card * ‖f‖^2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) Y]
    change (inner ℂ (∑ i ∈ T, v i) (∑ j ∈ T, v j)).re ≤ _
    simp only [sum_inner, inner_sum, Complex.re_sum]
    calc
      _ ≤ ∑ i ∈ T, ∑ j ∈ T, if i = j then ‖f‖^2 else 0 := by
        gcongr with i hi j hj
        split_ifs with h
        · subst j; exact (normv _).le
        · exact cross hj hi (Ne.symm h)
      _ = T.card * ‖f‖^2 := by simp
  have allPair : (inner ℂ Y ψ).re = T.card * ‖f‖^2 := by
    simp only [Y, sum_inner, Complex.re_sum]
    rw [Finset.sum_congr rfl paired]
    simp
  have residual := sq_nonneg ‖Y - ψ‖
  rw [norm_sub_sq (𝕜 := ℂ)] at residual
  change 0 ≤ ‖Y‖^2 - 2 * (inner ℂ Y ψ).re + ‖ψ‖^2 at residual
  rw [allPair] at residual
  change (T.card : ℝ) * ‖f‖^2 ≤ ‖ψ‖^2
  linarith

end ThermalCrystals.Spectator
