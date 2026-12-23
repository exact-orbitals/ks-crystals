module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import ThermalCrystals.Ground.AxisRescalingPolynomialRay

/-! The even order-six axis trace of a harmonic limit with polynomial growth. -/

@[expose] public noncomputable section
open Set Polynomial
open scoped ContDiff
namespace ThermalCrystals.Ground.HarmonicGrowth

/-- For a finite Taylor expansion of order six, a trace that is
six-homogeneous on a positive ray is even on that line. This formulation
also applies in the product chart once harmonic growth supplies its
finite Taylor expansion. -/
theorem finite_taylor_sixth_ray_even {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E → ℂ}
    (representation : ∀ x, u x = ∑ j ∈ Finset.range 7, ((j.factorial : ℝ)⁻¹) •
      iteratedFDeriv ℝ j u 0 (fun _ => x)) (v : E)
    (trace : ∀ t : ℝ, 0 < t → u (t • v) = (t : ℂ)^6*u v) :
    u (-v) = u v := by
  let c (j : ℕ) : ℂ :=
    ((j.factorial : ℝ)⁻¹ : ℂ) * iteratedFDeriv ℝ j u 0 (fun _ => v)
  let q : Polynomial ℂ := ∑ j ∈ Finset.range 7, C (c j) * X^j
  have hq (t : ℝ) : q.eval (t : ℂ) = u (t • v) := by
    rw [representation (t • v)]
    simp only [q, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    apply Finset.sum_congr rfl
    intro j _
    rw [(iteratedFDeriv ℝ j u 0).map_smul_univ]
    simp only [c, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Complex.real_smul, Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_inv]
    ac_rfl
  have h := polynomial_sixth_ray_neg_one q (u v) fun t ht => (hq t).trans (trace t ht)
  have hn : q.eval (-1) = u (-v) := by simpa using hq (-1)
  exact hn.symm.trans h

end ThermalCrystals.Ground.HarmonicGrowth
