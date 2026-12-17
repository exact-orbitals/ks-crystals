import ThermalCrystals.BoxSlaterDeterminant
import Mathlib.GroupTheory.Perm.Fin

/-! The one-particle determinant marginal, proved rather than assumed. -/
open MeasureTheory
noncomputable section
namespace ThermalCrystals

/-- A permutation is determined by all but its zeroth value. -/
theorem box_perm_eq_of_succ {n : ℕ} (σ τ : Equiv.Perm (Fin (n + 1)))
    (h : ∀ j : Fin n, σ j.succ = τ j.succ) : σ = τ := by
  have hs : (∑ i : Fin (n + 1), (σ i : ℕ)) = ∑ i : Fin (n + 1), (τ i : ℕ) := by
    rw [Equiv.sum_comp, Equiv.sum_comp]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hs
  have ht : (∑ j : Fin n, (σ j.succ : ℕ)) = ∑ j : Fin n, (τ j.succ : ℕ) := by
    simp_rw [h]
  have h0 : σ 0 = τ 0 := Fin.ext (by omega)
  exact Equiv.ext (Fin.cases h0 h)

/-- An arbitrary first column in the determinant: orthogonality of the other
columns leaves `n!` times the square norm of that column. This also applies
to derivative values, without any orthogonality assumption on derivatives. -/
theorem integral_det_sq_column {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [SigmaFinite μ] {n : ℕ} (u : Fin (n + 1) → A → ℝ)
    (hu : ∀ i, MemLp (u i) 2 μ)
    (horth : ∀ i j, (∫ x, u i x * u j x ∂μ) = if i = j then 1 else 0) (v : Fin (n + 1) → ℝ) :
    (∫ x : Fin n → A,
      (Matrix.of (fun i j => Fin.cases (v i) (fun j => u i (x j)) j)).det ^ 2 ∂Measure.pi (fun _ => μ)) =
      (n.factorial : ℝ) * ∑ i, v i ^ 2 := by
  let ν := Measure.pi (fun _ : Fin n => μ)
  let b (σ : Equiv.Perm (Fin (n + 1))) (x : Fin n → A) :=
    v (σ 0) * ∏ i, u (σ i.succ) (x i)
  have hi (σ τ : Equiv.Perm (Fin (n + 1))) :
      Integrable (fun x => b σ x * b τ x) ν := by
    have hh := Integrable.fintype_prod (μ := fun _ : Fin n => μ)
      (f := fun i x => u (σ i.succ) x * u (τ i.succ) x)
      (fun i => (hu (σ i.succ)).integrable_mul (hu (τ i.succ)))
    convert hh.const_mul (v (σ 0) * v (τ 0)) using 1
    ext x
    dsimp [b]
    rw [Finset.prod_mul_distrib]
    ring
  have hv (σ τ : Equiv.Perm (Fin (n + 1))) :
      (∫ x, b σ x * b τ x ∂ν) = if σ = τ then v (σ 0) ^ 2 else 0 := by
    have hp : ∀ x, b σ x * b τ x = (v (σ 0) * v (τ 0)) *
        ∏ i, u (σ i.succ) (x i) * u (τ i.succ) (x i) := by
      intro x
      dsimp [b]
      rw [Finset.prod_mul_distrib]
      ring
    simp_rw [hp]
    rw [integral_const_mul]
    dsimp only [ν]
    rw [integral_fintype_prod_eq_prod (fun (i : Fin n) (x : A) => u (σ i.succ) x * u (τ i.succ) x)]
    simp_rw [horth]
    by_cases he : σ = τ
    · subst τ
      simp [sq]
    · have hj : ∃ j : Fin n, σ j.succ ≠ τ j.succ := by
        by_contra hc
        push_neg at hc
        exact he (box_perm_eq_of_succ σ τ hc)
      obtain ⟨j, hj⟩ := hj
      have hz : (∏ i : Fin n, if σ i.succ = τ i.succ then (1 : ℝ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
      rw [hz, mul_zero, if_neg he]
  let c (σ : Equiv.Perm (Fin (n + 1))) : ℝ := (Equiv.Perm.sign σ : ℤ)
  have hc (σ : Equiv.Perm (Fin (n + 1))) : c σ * c σ = 1 := by
    obtain hs | hs := Int.units_eq_one_or (Equiv.Perm.sign σ) <;> simp [c, hs]
  have hit (σ τ : Equiv.Perm (Fin (n + 1))) :
      Integrable (fun x => c σ * c τ * (b σ x * b τ x)) ν :=
    (hi σ τ).const_mul _
  calc
    _ = ∫ x, ∑ σ : Equiv.Perm (Fin (n + 1)), ∑ τ : Equiv.Perm (Fin (n + 1)),
        c σ * c τ * (b σ x * b τ x) ∂ν := by
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [Matrix.det_apply', Matrix.of_apply, sq, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      apply Finset.sum_congr rfl
      intro τ _
      dsimp [b, c]
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp only [Fin.cases_zero, Fin.cases_succ]
      ring
    _ = ∑ σ : Equiv.Perm (Fin (n + 1)), ∑ τ : Equiv.Perm (Fin (n + 1)),
        ∫ x, c σ * c τ * (b σ x * b τ x) ∂ν := by
      rw [integral_finsetSum _ (fun σ _ => integrable_finsetSum _ (fun τ _ => hit σ τ))]
      apply Finset.sum_congr rfl
      intro σ _
      exact integral_finsetSum _ (fun τ _ => hit σ τ)
    _ = ∑ σ : Equiv.Perm (Fin (n + 1)), v (σ 0) ^ 2 := by
      apply Finset.sum_congr rfl
      intro σ _
      simp_rw [integral_const_mul, hv]
      simp [hc]
    _ = _ := by
      rw [← Equiv.sum_comp (Equiv.Perm.decomposeFin.symm)]
      simp only [Fintype.sum_prod_type, Equiv.Perm.decomposeFin_symm_apply_zero]
      simp [Fintype.card_perm, ← Finset.mul_sum]

/-- Integrating all but one coordinate gives the actual fixed-coordinate
marginal of the determinant square. -/
theorem integral_det_sq_fixed_first {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [SigmaFinite μ] {n : ℕ} (u : Fin (n + 1) → A → ℝ)
    (hu : ∀ i, MemLp (u i) 2 μ)
    (horth : ∀ i j, (∫ x, u i x * u j x ∂μ) = if i = j then 1 else 0) (z : A) :
    (∫ x : Fin n → A,
      (Matrix.of (fun i j => u i ((Fin.cons z x : Fin (n + 1) → A) j))).det ^ 2 ∂Measure.pi (fun _ => μ)) =
      (n.factorial : ℝ) * ∑ i, u i z ^ 2 := by
  have he (x : Fin n → A) :
      (Matrix.of (fun i j => u i ((Fin.cons z x : Fin (n + 1) → A) j))) =
      Matrix.of (fun i j => Fin.cases (u i z) (fun j => u i (x j)) j) := by
    ext i j
    exact Fin.cases rfl (fun _ => rfl) j
  simp_rw [he]
  exact integral_det_sq_column μ u hu horth (fun i => u i z)

/-- The actual one-particle marginal of the normalized Slater determinant.
Spin may be included in `A`; summing the spin variable yields spatial density. -/
theorem boxSlater_density_identity {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [SigmaFinite μ] {n : ℕ} (u : Fin (n + 1) → A → ℝ)
    (hu : ∀ i, MemLp (u i) 2 μ)
    (horth : ∀ i j, (∫ x, u i x * u j x ∂μ) = if i = j then 1 else 0) (z : A) :
    (n + 1 : ℝ) * (∫ x : Fin n → A, boxSlater u (Fin.cons z x) ^ 2
      ∂Measure.pi (fun _ => μ)) = ∑ i, u i z ^ 2 := by
  simp only [boxSlater, mul_pow]
  rw [integral_const_mul, integral_det_sq_fixed_first μ u hu horth z]
  have hp : (0 : ℝ) < ((n + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (n + 1)
  rw [inv_pow, Real.sq_sqrt hp.le, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  field_simp

end ThermalCrystals
