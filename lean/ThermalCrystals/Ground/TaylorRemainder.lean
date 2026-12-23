module

public import Mathlib.Analysis.Calculus.TaylorIntegral
public import ThermalCrystals.Ground.HarmonicPolynomial

/-!
# Taylor remainders in several variables

Generic facts for the Taylor split of the first-tag increment `B(x, y)` in the first tag `x`:

* `taylorPolyAt`: the Taylor polynomial of a function on a normed space;
* `taylor_remainder_le`: if `f` is `C^{n+1}` along the segment `[a, a + y]` with
  `‖D^{n+1} f‖ ≤ C` there, then `‖f (a + y) − Σ_{k ≤ n} D^k f(a)[y^k]/k!‖ ≤ C ‖y‖^{n+1}`
  (from Mathlib's integral form `map_add_eq_sum_add_integral_iteratedFDeriv`);
* `multilinear_apply_diag_eq_sum`: `A[x^k] = Σ_ι x^ι A[e_ι]` on `ℝ³`.
-/

@[expose] public noncomputable section
open Set Metric MeasureTheory
open scoped Nat

namespace ThermalCrystals.Ground

section General

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F]

/-- The Taylor polynomial of degree `p` at `z`, evaluated at the displacement `h`. -/
def taylorPolyAt {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (F : E → V) (p : ℕ) (z h : E) : V :=
  ∑ j ∈ Finset.range (p + 1), (j.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ j F z (fun _ => h)

/-- Integral form of the Taylor remainder. -/
theorem taylor_remainder_eq {f : E → F} {n : ℕ} {a y : E}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ (n + 1) f (a + t • y)) :
    f (a + y) - taylorPolyAt f n a y =
      (n ! : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1,
        (1 - t) ^ n • iteratedFDeriv ℝ (n + 1) f (a + t • y) (fun _ => y) := by
  rw [map_add_eq_sum_add_integral_iteratedFDeriv hf, taylorPolyAt, add_sub_cancel_left]

/-- **Taylor remainder bound.** -/
theorem taylor_remainder_le {f : E → F} {n : ℕ} {a y : E} {C : ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ (n + 1) f (a + t • y))
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ (n + 1) f (a + t • y)‖ ≤ C) :
    ‖f (a + y) - taylorPolyAt f n a y‖ ≤ C * ‖y‖ ^ (n + 1) := by
  rw [taylor_remainder_eq hf, norm_smul]
  have hI : ‖∫ t in (0 : ℝ)..1,
      (1 - t) ^ n • iteratedFDeriv ℝ (n + 1) f (a + t • y) (fun _ => y)‖ ≤
      C * ‖y‖ ^ (n + 1) * |1 - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      rw [uIoc_of_le zero_le_one] at ht
      exact Ioc_subset_Icc_self ht
    have hn := (ContinuousMultilinearMap.le_opNorm
      (iteratedFDeriv ℝ (n + 1) f (a + t • y)) (fun _ => y))
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hn
    rw [norm_smul, norm_pow, Real.norm_eq_abs]
    have h1 : |1 - t| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg _)
      (by rw [abs_of_nonneg (by linarith [ht'.2])]; linarith [ht'.1])
    calc |1 - t| ^ n * ‖iteratedFDeriv ℝ (n + 1) f (a + t • y) (fun _ => y)‖
        ≤ 1 * (C * ‖y‖ ^ (n + 1)) := by
          refine mul_le_mul h1 (hn.trans ?_) (norm_nonneg _) zero_le_one
          exact mul_le_mul_of_nonneg_right (hb t ht') (by positivity)
      _ = C * ‖y‖ ^ (n + 1) := one_mul _
  have hfac : ‖((n ! : ℝ))⁻¹‖ ≤ 1 := by
    rw [norm_inv, Real.norm_eq_abs, abs_of_pos (by exact_mod_cast Nat.factorial_pos n)]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero n))
  have hC : 0 ≤ C * ‖y‖ ^ (n + 1) :=
    (norm_nonneg _).trans (hI.trans (by simp))
  simp only [sub_zero, abs_one, mul_one] at hI
  calc ‖((n ! : ℝ))⁻¹‖ * _ ≤ 1 * (C * ‖y‖ ^ (n + 1)) :=
        mul_le_mul hfac hI (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

end General

/-- **Multilinear maps on the diagonal in coordinates:** `A[x^k] = Σ_ι x^ι A[e_ι]`. -/
theorem multilinear_apply_diag_eq_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} (A : ContinuousMultilinearMap ℝ (fun _ : Fin k => Phys) F) (x : Phys) :
    A (fun _ => x) = ∑ ι : Fin k → Fin 3,
      (∏ t, x (ι t)) • A (fun t => EuclideanSpace.single (ι t) (1 : ℝ)) := by
  have hx : x = ∑ i : Fin 3, x i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [hx]
  rw [ContinuousMultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [ContinuousMultilinearMap.map_smul_univ]

end ThermalCrystals.Ground
