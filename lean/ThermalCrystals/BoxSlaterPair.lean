module

public import ThermalCrystals.BoxSlaterMarginal

/-! The pair density of a Slater determinant. -/

open MeasureTheory
@[expose] public noncomputable section
namespace ThermalCrystals

/-- Two permutations agreeing off the first two coordinates differ only by
the swap of those coordinates. -/
theorem box_perm_eq_or_swap_of_tail {n : ℕ} (σ τ : Equiv.Perm (Fin (n + 2)))
    (h : ∀ r : Fin n, σ r.succ.succ = τ r.succ.succ) :
    σ = τ ∨ σ = τ * Equiv.swap 0 (0 : Fin (n + 1)).succ := by
  have hfirst : σ 0 = τ 0 ∨ σ 0 = τ (0 : Fin (n + 1)).succ := by
    have hh : ∀ i : Fin (n + 2), τ i = σ 0 → σ 0 = τ 0 ∨ σ 0 = τ (0 : Fin (n + 1)).succ := by
      intro i
      refine Fin.cases (fun he => Or.inl he.symm) (fun j => ?_) i
      refine Fin.cases (fun he => Or.inr he.symm) (fun r he => ?_) j
      have heq : r.succ.succ = (0 : Fin (n + 2)) := σ.injective ((h r).trans he)
      simp at heq
    exact hh (τ.symm (σ 0)) (τ.apply_symm_apply _)
  have hs : (∑ i : Fin (n + 2), (σ i : ℕ)) = ∑ i : Fin (n + 2), (τ i : ℕ) := by
    rw [Equiv.sum_comp, Equiv.sum_comp]
  simp only [Fin.sum_univ_succ] at hs
  simp_rw [h] at hs
  rcases hfirst with h0 | h0
  · have h1 : σ (0 : Fin (n + 1)).succ = τ (0 : Fin (n + 1)).succ := by
      apply Fin.ext
      have hv := congrArg Fin.val h0
      omega
    left
    apply Equiv.ext
    intro i
    exact Fin.cases h0 (fun j => Fin.cases h1 (fun r => h r) j) i
  · have h1 : σ (0 : Fin (n + 1)).succ = τ 0 := by
      apply Fin.ext
      have hv := congrArg Fin.val h0
      omega
    right
    apply Equiv.ext
    intro i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun r => ?_) j) i
    · simpa [Equiv.Perm.mul_apply] using h0
    · simpa [Equiv.Perm.mul_apply] using h1
    · have hz : r.succ.succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero _
      have ho : r.succ.succ ≠ (0 : Fin (n + 1)).succ := by
        intro he
        exact Fin.succ_ne_zero r (Fin.succ_inj.mp he)
      change σ r.succ.succ = τ (Equiv.swap 0 (0 : Fin (n + 1)).succ r.succ.succ)
      rw [Equiv.swap_apply_of_ne_of_ne hz ho]
      exact h r

/-- Summing over ordered distinct first-column labels gives the direct-minus-
exchange expression. The diagonal terms cancel identically. -/
theorem box_pair_column_sum {n : ℕ} (v w : Fin (n + 2) → ℝ) :
    (∑ σ : Equiv.Perm (Fin (n + 2)),
      (v (σ 0) ^ 2 * w (σ (0 : Fin (n + 1)).succ) ^ 2 - v (σ 0) * w (σ (0 : Fin (n + 1)).succ) * v (σ (0 : Fin (n + 1)).succ) * w (σ 0))) =
      (n.factorial : ℝ) *
        ((∑ i, v i ^ 2) * (∑ i, w i ^ 2) - (∑ i, v i * w i) ^ 2) := by
  let f (i j : Fin (n + 2)) : ℝ := v i ^ 2 * w j ^ 2 - v i * w j * v j * w i
  change (∑ σ : Equiv.Perm (Fin (n + 2)), f (σ 0) (σ (0 : Fin (n + 1)).succ)) = _
  rw [← Equiv.sum_comp (Equiv.Perm.decomposeFin'.symm)]
  simp only [Fintype.sum_prod_type, Equiv.Perm.decomposeFin'_symm,
    Equiv.Perm.decomposeFin'Symm_zero, Equiv.Perm.decomposeFin'Symm_succ]
  have he (i : Fin (n + 2)) :
      (∑ σ : Equiv.Perm (Fin (n + 1)), f i (i.succAbove (σ 0))) =
        (n.factorial : ℝ) * ∑ j, f i j := by
    rw [← Equiv.sum_comp (Equiv.Perm.decomposeFin.symm)]
    simp only [Fintype.sum_prod_type, Equiv.Perm.decomposeFin_symm_apply_zero]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    congr 1
    have hd : f i i = 0 := by dsimp [f]; ring
    rw [i.sum_univ_succAbove (f i), hd, zero_add]
  simp_rw [he]
  rw [← Finset.mul_sum]
  congr 1
  have ht (i : Fin (n + 2)) : (∑ j, f i j) =
      v i ^ 2 * (∑ j, w j ^ 2) - (v i * w i) * (∑ j, v j * w j) := by
    calc
      _ = ∑ j, (v i ^ 2 * w j ^ 2 - (v i * w i) * (v j * w j)) := by
        apply Finset.sum_congr rfl
        intro j _
        dsimp [f]
        ring
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp_rw [ht]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  ring

/-- The square of a determinant with two fixed columns, integrated over the other coordinates, is
a multiple of the Gram determinant of the two columns. -/
theorem integral_det_sq_two_columns {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [SigmaFinite μ] {n : ℕ} (u : Fin (n + 2) → A → ℝ)
    (hu : ∀ i, MemLp (u i) 2 μ)
    (horth : ∀ i j, (∫ x, u i x * u j x ∂μ) = if i = j then 1 else 0)
    (v w : Fin (n + 2) → ℝ) :
    (∫ x : Fin n → A, (Matrix.of (fun i j =>
      Fin.cases (v i) (fun j => Fin.cases (w i) (fun r => u i (x r)) j) j)).det ^ 2
      ∂Measure.pi (fun _ => μ)) =
      (n.factorial : ℝ) *
        ((∑ i, v i ^ 2) * (∑ i, w i ^ 2) - (∑ i, v i * w i) ^ 2) := by
  let ν := Measure.pi (fun _ : Fin n => μ)
  let one : Fin (n + 2) := (0 : Fin (n + 1)).succ
  let S : Equiv.Perm (Fin (n + 2)) := Equiv.swap 0 one
  let a (σ : Equiv.Perm (Fin (n + 2))) : ℝ := v (σ 0) * w (σ one)
  let b (σ : Equiv.Perm (Fin (n + 2))) (x : Fin n → A) :=
    a σ * ∏ r, u (σ r.succ.succ) (x r)
  let c (σ : Equiv.Perm (Fin (n + 2))) : ℝ := (Equiv.Perm.sign σ : ℤ)
  have hfix (r : Fin n) : S r.succ.succ = r.succ.succ := by
    apply Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
    intro he
    exact Fin.succ_ne_zero r (Fin.succ_inj.mp he)
  have hS (σ : Equiv.Perm (Fin (n + 2))) : σ * S ≠ σ := by
    intro he
    have hz := congrArg (fun π : Equiv.Perm (Fin (n + 2)) => π 0) he
    have ho : one = 0 := σ.injective (by simpa [S, Equiv.Perm.mul_apply] using hz)
    exact Fin.succ_ne_zero _ ho
  have hc (σ : Equiv.Perm (Fin (n + 2))) : c σ * c σ = 1 := by
    obtain hs | hs := Int.units_eq_one_or (Equiv.Perm.sign σ) <;> simp [c, hs]
  have hcs (σ : Equiv.Perm (Fin (n + 2))) : c σ * c (σ * S) = -1 := by
    have hne : (0 : Fin (n + 2)) ≠ one := (Fin.succ_ne_zero _).symm
    obtain hs | hs := Int.units_eq_one_or (Equiv.Perm.sign σ) <;>
      simp [c, S, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hne, hs]
  have hi (σ τ : Equiv.Perm (Fin (n + 2))) : Integrable (fun x => b σ x * b τ x) ν := by
    have hh := Integrable.fintype_prod (μ := fun _ : Fin n => μ)
      (f := fun r x => u (σ r.succ.succ) x * u (τ r.succ.succ) x)
      (fun r => (hu (σ r.succ.succ)).integrable_mul (hu (τ r.succ.succ)))
    convert hh.const_mul (a σ * a τ) using 1
    ext x
    dsimp [b]
    rw [Finset.prod_mul_distrib]
    ring
  have hp (σ τ : Equiv.Perm (Fin (n + 2))) :
      (∏ r : Fin n, if σ r.succ.succ = τ r.succ.succ then (1 : ℝ) else 0) =
        if τ = σ ∨ τ = σ * S then 1 else 0 := by
    by_cases he : τ = σ ∨ τ = σ * S
    · rw [ite_eq_left he]
      rcases he with rfl | rfl
      · simp
      · simp only [Equiv.Perm.mul_apply, hfix, ite_true, Finset.prod_const_one]
    · rw [ite_eq_right he]
      have hj : ∃ r : Fin n, σ r.succ.succ ≠ τ r.succ.succ := by
        by_contra hh
        push Not at hh
        exact he (box_perm_eq_or_swap_of_tail τ σ (fun r => (hh r).symm))
      obtain ⟨r, hr⟩ := hj
      exact Finset.prod_eq_zero (Finset.mem_univ r) (ite_eq_right hr)
  have hv (σ τ : Equiv.Perm (Fin (n + 2))) :
      (∫ x, b σ x * b τ x ∂ν) = a σ * a τ * (if τ = σ ∨ τ = σ * S then 1 else 0) := by
    have he : (fun x => b σ x * b τ x) = fun x => (a σ * a τ) *
        ∏ r : Fin n, u (σ r.succ.succ) (x r) * u (τ r.succ.succ) (x r) := by
      ext x
      dsimp [b]
      rw [Finset.prod_mul_distrib]
      ring
    rw [he, integral_const_mul]
    dsimp only [ν]
    rw [integral_fintype_prod_eq_prod (fun (r : Fin n) (x : A) =>
      u (σ r.succ.succ) x * u (τ r.succ.succ) x)]
    simp_rw [horth]
    rw [hp]
  have hit (σ τ : Equiv.Perm (Fin (n + 2))) :
      Integrable (fun x => c σ * c τ * (b σ x * b τ x)) ν := (hi σ τ).const_mul _
  have hterm (σ τ : Equiv.Perm (Fin (n + 2))) :
      c σ * c τ * (a σ * a τ * (if τ = σ ∨ τ = σ * S then 1 else 0)) =
      (if τ = σ then a σ ^ 2 else 0) + (if τ = σ * S then -(a σ * a (σ * S)) else 0) := by
    by_cases he : τ = σ
    · subst τ
      simp [(hS σ).symm, hc σ]
      ring
    · by_cases hs : τ = σ * S
      · subst τ
        simp [hS σ, hcs σ]
      · simp [he, hs]
  calc
    _ = ∫ x, ∑ σ : Equiv.Perm (Fin (n + 2)), ∑ τ : Equiv.Perm (Fin (n + 2)),
        c σ * c τ * (b σ x * b τ x) ∂ν := by
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [Matrix.det_apply', Matrix.of_apply, sq, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      apply Finset.sum_congr rfl
      intro τ _
      simp only [Fin.prod_univ_succ, Fin.cases_zero, Fin.cases_succ]
      dsimp [a, b, c, one]
      ring
    _ = ∑ σ : Equiv.Perm (Fin (n + 2)), ∑ τ : Equiv.Perm (Fin (n + 2)),
        ∫ x, c σ * c τ * (b σ x * b τ x) ∂ν := by
      rw [integral_finsetSum _ (fun σ _ => integrable_finsetSum _ (fun τ _ => hit σ τ))]
      apply Finset.sum_congr rfl
      intro σ _
      exact integral_finsetSum _ (fun τ _ => hit σ τ)
    _ = ∑ σ : Equiv.Perm (Fin (n + 2)), (a σ ^ 2 - a σ * a (σ * S)) := by
      apply Finset.sum_congr rfl
      intro σ _
      simp_rw [integral_const_mul, hv, hterm]
      rw [Finset.sum_add_distrib]
      simp
      ring
    _ = _ := by
      convert box_pair_column_sum v w using 1
      apply Finset.sum_congr rfl
      intro σ _
      simp only [a, S, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
      ring

/-- The pair density of the Slater determinant, `N(N - 1)` times its two-particle marginal, is the
direct density minus the exchange density. -/
theorem boxSlater_pair_density_identity {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [SigmaFinite μ] {n : ℕ} (u : Fin (n + 2) → A → ℝ)
    (hu : ∀ i, MemLp (u i) 2 μ)
    (horth : ∀ i j, (∫ x, u i x * u j x ∂μ) = if i = j then 1 else 0) (z y : A) :
    ((n + 2 : ℝ) * (n + 1)) *
      (∫ x : Fin n → A, boxSlater u (Fin.cons z (Fin.cons y x)) ^ 2
        ∂Measure.pi (fun _ => μ)) =
      (∑ i, u i z ^ 2) * (∑ i, u i y ^ 2) - (∑ i, u i z * u i y) ^ 2 := by
  have he (x : Fin n → A) :
      (Matrix.of (fun i j => u i ((Fin.cons z (Fin.cons y x) : Fin (n + 2) → A) j))) =
      Matrix.of (fun i j => Fin.cases (u i z) (fun j => Fin.cases (u i y) (fun r => u i (x r)) j) j) := by
    ext i j
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) j
  simp only [boxSlater, mul_pow]
  rw [integral_const_mul]
  simp_rw [he]
  rw [integral_det_sq_two_columns μ u hu horth (fun i => u i z) (fun i => u i y)]
  have hp : (0 : ℝ) < ((n + 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (n + 2)
  rw [inv_pow, Real.sq_sqrt hp.le, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  field_simp; ring

/-- Direct minus exchange density of real orbitals. It is the pair density of their Slater
determinant, by `boxSlater_pair_density_identity`. -/
def boxPairDensity {A : Type*} {n : ℕ} (u : Fin n → A → ℝ) (x y : A) : ℝ :=
  (∑ i, u i x ^ 2) * (∑ i, u i y ^ 2) - (∑ i, u i x * u i y) ^ 2

end ThermalCrystals
