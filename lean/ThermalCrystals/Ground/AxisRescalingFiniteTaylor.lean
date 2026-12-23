module

public import Mathlib.Analysis.Calculus.Taylor

/-! Finite Taylor expansion from vanishing higher derivatives by restriction to lines. -/

@[expose] public noncomputable section
open Set
open scoped ContDiff
namespace ThermalCrystals.Ground.AxisBootstrap

/-- A vanished derivative of order n+1 gives the exact n-th finite Taylor
expression on the full vector space. The one-variable remainder is zero
on every segment from the origin. -/
theorem finite_taylor_of_iteratedFDeriv_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : E → ℂ} {n : ℕ}
    (hH : ContDiff ℝ ∞ H) (hz : ∀ x, iteratedFDeriv ℝ (n+1) H x = 0) (x : E) :
    H x = ∑ k ∈ Finset.range (n+1), ((k.factorial:ℝ)⁻¹) •
      iteratedFDeriv ℝ k H 0 (fun _ => x) := by
  let a : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight x
  have ha (s : ℝ) : a s = s • x := rfl
  let f : ℝ → ℂ := H ∘ a
  have hf : ContDiff ℝ ∞ f := hH.comp a.contDiff
  have I : UniqueDiffOn ℝ (Icc (0:ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have D (k : ℕ) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      iteratedDerivWithin k f (Icc 0 1) s =
        iteratedFDeriv ℝ k H (a s) (fun _ => x) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv I
      (hf.of_le (show (k: WithTop ℕ∞) ≤ ∞ by simp)).contDiffAt hs,
      iteratedDeriv_eq_iteratedFDeriv]
    rw [show f = H ∘ a from rfl, a.iteratedFDeriv_comp_right hH s (by simp)]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, ha, one_smul]
  have E : ‖f 1 - taylorWithinEval f n (Icc 0 1) 0 1‖ ≤ 0 := by
    have R := taylor_mean_remainder_bound (f := f) (n := n) (a := 0) (b := 1) (C := 0)
      ((hf.of_le (by simp)).contDiffOn) (right_mem_Icc.2 zero_le_one) (fun s hs => by
        rw [D _ _ hs, hz (a s), zero_apply, norm_zero])
    simpa only [zero_mul, zero_div] using R
  have he := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm E (norm_nonneg _)))
  change H (a 1) = _ at he
  rw [ha, one_smul] at he
  rw [he]
  simp only [taylorWithinEval, taylorWithin, map_sum, PolynomialModule.comp_eval,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_zero,
    PolynomialModule.eval_single, one_pow, one_smul, taylorCoeffWithin]
  apply Finset.sum_congr rfl
  intro k _
  rw [D _ 0 (left_mem_Icc.2 zero_le_one), ha, zero_smul]

end ThermalCrystals.Ground.AxisBootstrap
