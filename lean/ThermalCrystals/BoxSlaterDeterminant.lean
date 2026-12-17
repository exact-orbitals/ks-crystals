import ThermalCrystals.Defs
import Mathlib.MeasureTheory.Integral.Pi

/-! Determinant infrastructure for the fixed-box Slater construction.
Real orbitals suffice for the tensor sine modes, with spin included in the
one-particle space. No determinant marginal or Sobolev identity is assumed. -/
open MeasureTheory
noncomputable section
namespace ThermalCrystals

/-- Normalized real Slater determinant. In the fixed-box construction the
one-particle argument consists of position and spin. The vacuum value is one. -/
def boxSlater {A : Type*} {n : ℕ} (u : Fin n → A → ℝ) (x : Fin n → A) : ℝ :=
  (Real.sqrt (n.factorial : ℝ))⁻¹ * (Matrix.of (fun i j => u i (x j))).det

/-- The determinant vanishes when any particle is outside every orbital's
support. This applies to zero-extended box orbitals without any boundary data. -/
theorem boxSlater_eq_zero_outside {A : Type*} {n : ℕ} (u : Fin n → A → ℝ)
    (S : Set A) (hu : ∀ i x, x ∉ S → u i x = 0)
    (x : Fin n → A) (j : Fin n) (hj : x j ∉ S) : boxSlater u x = 0 := by
  unfold boxSlater
  rw [Matrix.det_apply']
  have hh : ∀ σ : Equiv.Perm (Fin n), (∏ i, u (σ i) (x i)) = 0 := by
    intro σ
    exact Finset.prod_eq_zero (Finset.mem_univ j) (hu (σ j) (x j) hj)
  simp [Matrix.of_apply, hh]

/-- Explicit antisymmetry under particle permutation. -/
theorem boxSlater_permute {A : Type*} {n : ℕ} (u : Fin n → A → ℝ)
    (x : Fin n → A) (σ : Equiv.Perm (Fin n)) :
    boxSlater u (x ∘ σ) = (Equiv.Perm.sign σ : ℤ) * boxSlater u x := by
  unfold boxSlater
  have h := Matrix.det_permute' σ (Matrix.of (fun i j => u i (x j)))
  change (Real.sqrt (n.factorial : ℝ))⁻¹ *
    ((Matrix.of (fun i j => u i (x j))).submatrix id σ).det = _
  rw [h]
  ring

/-- Determinant normalization proved by the finite permutation expansion and
Fubini. Every product is integrable by the `L²` assumptions. -/
theorem integral_det_sq_of_orthonormal {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [SigmaFinite μ] {n : ℕ} (u : Fin n → A → ℝ)
    (hu : ∀ i, MemLp (u i) 2 μ)
    (horth : ∀ i j, (∫ x, u i x * u j x ∂μ) = if i = j then 1 else 0) :
    (∫ x : Fin n → A, (Matrix.of (fun i j => u i (x j))).det ^ 2
      ∂Measure.pi (fun _ => μ)) = (n.factorial : ℝ) := by
  let ν := Measure.pi (fun _ : Fin n => μ)
  let b (σ : Equiv.Perm (Fin n)) (x : Fin n → A) := ∏ i, u (σ i) (x i)
  have hi (σ τ : Equiv.Perm (Fin n)) : Integrable (fun x => b σ x * b τ x) ν := by
    simp only [b, ← Finset.prod_mul_distrib]
    exact Integrable.fintype_prod (μ := fun _ : Fin n => μ)
      (f := fun i x => u (σ i) x * u (τ i) x)
      (fun i => (hu (σ i)).integrable_mul (hu (τ i)))
  have hv (σ τ : Equiv.Perm (Fin n)) :
      (∫ x, b σ x * b τ x ∂ν) = if σ = τ then 1 else 0 := by
    simp only [b, ← Finset.prod_mul_distrib]
    dsimp only [ν]
    rw [integral_fintype_prod_eq_prod (fun i x => u (σ i) x * u (τ i) x)]
    simp_rw [horth]
    by_cases he : σ = τ
    · subst τ
      simp
    · obtain ⟨j, hj⟩ : ∃ j, σ j ≠ τ j := by
        by_contra hc
        push_neg at hc
        exact he (Equiv.ext hc)
      rw [if_neg he]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
  let c (σ : Equiv.Perm (Fin n)) : ℝ := (Equiv.Perm.sign σ : ℤ)
  have hc (σ : Equiv.Perm (Fin n)) : c σ * c σ = 1 := by
    obtain hs | hs := Int.units_eq_one_or (Equiv.Perm.sign σ) <;> simp [c, hs]
  have hit (σ τ : Equiv.Perm (Fin n)) :
      Integrable (fun x => c σ * c τ * (b σ x * b τ x)) ν :=
    (hi σ τ).const_mul _
  calc
    _ = ∫ x, ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
        c σ * c τ * (b σ x * b τ x) ∂ν := by
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [Matrix.det_apply', Matrix.of_apply, sq, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      apply Finset.sum_congr rfl
      intro τ _
      dsimp [b, c]
      ring
    _ = ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
        ∫ x, c σ * c τ * (b σ x * b τ x) ∂ν := by
      rw [integral_finsetSum _ (fun σ _ => integrable_finsetSum _ (fun τ _ => hit σ τ))]
      apply Finset.sum_congr rfl
      intro σ _
      exact integral_finsetSum _ (fun τ _ => hit σ τ)
    _ = ∑ σ : Equiv.Perm (Fin n), 1 := by
      apply Finset.sum_congr rfl
      intro σ _
      simp_rw [integral_const_mul, hv]
      simp [hc]
    _ = _ := by simp [Fintype.card_perm]

/-- The Slater wavefunction has norm one, including the vacuum. -/
theorem boxSlater_normalized {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [SigmaFinite μ] {n : ℕ} (u : Fin n → A → ℝ)
    (hu : ∀ i, MemLp (u i) 2 μ)
    (horth : ∀ i j, (∫ x, u i x * u j x ∂μ) = if i = j then 1 else 0) :
    (∫ x : Fin n → A, boxSlater u x ^ 2 ∂Measure.pi (fun _ => μ)) = 1 := by
  simp only [boxSlater, mul_pow]
  rw [integral_const_mul, integral_det_sq_of_orthonormal μ u hu horth]
  have hp : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [inv_pow, Real.sq_sqrt hp.le]
  exact inv_mul_cancel₀ hp.ne'

end ThermalCrystals
