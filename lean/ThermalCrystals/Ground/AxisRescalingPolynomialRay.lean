module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-! The polynomial parity test on a sixth-order axis ray. -/

@[expose] public noncomputable section
open Set Polynomial
namespace ThermalCrystals.Ground.HarmonicGrowth

/-- A polynomial that agrees with a pure sixth power on a positive ray
has the same value at both unit endpoints of the line. -/
theorem polynomial_sixth_ray_neg_one (q : Polynomial ℂ) (p : ℂ)
    (h : ∀ t : ℝ, 0 < t → q.eval (t : ℂ) = (t : ℂ)^6*p) :
    q.eval (-1) = p := by
  let f : ℕ → ℂ := fun n => (n : ℂ) + 1
  have hi : Function.Injective f := by
    intro m n hmn
    have hz : (m : ℂ) = (n : ℂ) := add_right_cancel hmn
    exact_mod_cast hz
  let r := q - C p * X^6
  have hr : r = 0 := by
    refine r.eq_zero_of_infinite_isRoot ((Set.infinite_range_of_injective hi).mono ?_)
    rintro _ ⟨n, rfl⟩
    have hn : q.eval (((n : ℝ) + 1 : ℝ) : ℂ) =
        ((((n : ℝ) + 1 : ℝ) : ℂ)^6)*p := h _ (by positivity)
    have hn' : q.eval (f n) = (f n)^6*p := by
      simpa only [f, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one] using hn
    simp only [r, IsRoot, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
    exact sub_eq_zero.mpr (hn'.trans (mul_comm _ _))
  have he : q.eval (-1) - p * (-1 : ℂ)^6 = 0 := by
    simpa only [r, eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_zero] using
      congrArg (fun q : Polynomial ℂ => q.eval (-1)) hr
  have hpow : (-1 : ℂ)^6 = 1 := by norm_num
  rwa [hpow, mul_one, sub_eq_zero] at he

end ThermalCrystals.Ground.HarmonicGrowth
