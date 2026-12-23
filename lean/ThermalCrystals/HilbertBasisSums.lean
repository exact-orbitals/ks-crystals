module

public import Mathlib

/-!
# Parseval's identity for a Hilbert basis

Parseval's identity as a sum of squares, and the trace of a positive combination of rank-one
operators between two copies of a symmetric operator.
-/

@[expose] public section

namespace ThermalCrystals

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Parseval's identity: the squares of the coefficients sum to the square of the norm. -/
theorem hasSum_norm_inner_sq (b : HilbertBasis ι ℂ H) (y : H) :
    HasSum (fun i => ‖inner ℂ (b i) y‖ ^ 2) (‖y‖ ^ 2) := by
  have h := Complex.reCLM.hasSum (b.hasSum_inner_mul_inner y y)
  have e1 (i : ι) : Complex.reCLM (inner ℂ y (b i) * inner ℂ (b i) y) = ‖inner ℂ (b i) y‖ ^ 2 := by
    rw [← inner_conj_symm, Complex.conj_mul']
    simp [← Complex.ofReal_pow]
  have e2 : Complex.reCLM (inner ℂ y y) = ‖y‖ ^ 2 := by
    simp [← Complex.ofReal_pow]
  simp only [e1, e2] at h
  exact h

/-- A bounded operator keeps a weighted sum of squares finite. -/
theorem summable_weighted_norm_sq (w : ℕ → ℝ) (v : ℕ → H) (hw : ∀ i, 0 ≤ w i)
    (hs : Summable (fun i => w i * ‖v i‖ ^ 2)) (B : H →L[ℂ] H) :
    Summable (fun i => w i * ‖B (v i)‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (hw i) (sq_nonneg _))
    (fun i => ?_) (hs.mul_left (‖B‖ ^ 2))
  have hp := pow_le_pow_left₀ (norm_nonneg (B (v i))) (B.le_opNorm (v i)) 2
  have hm := mul_le_mul_of_nonneg_left hp (hw i)
  simpa only [mul_pow, mul_left_comm] using hm

/-- For a symmetric operator `B` and the state `∑ wᵢ |vᵢ⟩⟨vᵢ|`, the sum over a basis of the
expectations in `B bⱼ` is `∑ wᵢ ‖B vᵢ‖²`. -/
theorem tsum_weighted_norm_inner_sq (b : HilbertBasis ι ℂ H)
    (w : ℕ → ℝ) (v : ℕ → H) (hw : ∀ i, 0 ≤ w i)
    (hs : Summable (fun i => w i * ‖v i‖ ^ 2)) (B : H →L[ℂ] H)
    (hB : ∀ f g, inner ℂ f (B g) = inner ℂ (B f) g) :
    (∑' j, ∑' i, w i * ‖inner ℂ (v i) (B (b j))‖ ^ 2) =
      ∑' i, w i * ‖B (v i)‖ ^ 2 := by
  have hrow (i : ℕ) : HasSum (fun j => w i * ‖inner ℂ (v i) (B (b j))‖ ^ 2)
      (w i * ‖B (v i)‖ ^ 2) := by
    simpa only [hB, norm_inner_symm] using (hasSum_norm_inner_sq b (B (v i))).mul_left (w i)
  have hsum := summable_weighted_norm_sq w v hw hs B
  have hprod : Summable (fun x : ℕ × ι => w x.1 * ‖inner ℂ (v x.1) (B (b x.2))‖ ^ 2) :=
    (summable_prod_of_nonneg (fun x => mul_nonneg (hw x.1) (sq_nonneg _))).mpr
      ⟨fun i => (hrow i).summable, by simpa only [(hrow _).tsum_eq] using hsum⟩
  exact (Summable.tsum_comm (f := fun (i : ℕ) (j : ι) => w i * ‖inner ℂ (v i) (B (b j))‖ ^ 2)
    hprod).trans (tsum_congr fun i => (hrow i).tsum_eq)

end ThermalCrystals
