import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval

/-! # Finite Taylor formulas and coordinate polynomials from a vanishing derivative -/

noncomputable section
open Set
open scoped ContDiff
namespace ThermalCrystals.Ground.HarmonicGrowth

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- Ordinary derivatives of the restriction to a ray are the repeated directional
derivatives of the original function along the same vector. -/
theorem iteratedDeriv_ray {f : E → F} (smooth : ContDiff ℝ ∞ f) (x : E) (j : ℕ) (t : ℝ) :
    iteratedDeriv j (fun s : ℝ => f (s • x)) t =
      iteratedFDeriv ℝ j f (t • x) (fun _ => x) := by
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight x
  change iteratedDeriv j (f ∘ L) t = _
  rw [iteratedDeriv_eq_iteratedFDeriv,L.iteratedFDeriv_comp_right smooth _ (by simp)]
  simp [L]

/-- Vanishing of the next ordinary derivative on every ray makes the Taylor
expansion at zero exact. The target may be any real Banach space. -/
theorem finiteTaylor_of_ray_iteratedDeriv_zero {d : ℕ} {f : E → F} (smooth : ContDiff ℝ ∞ f)
    (vanish : ∀ x : E, ∀ t : ℝ, iteratedDeriv (d+1) (fun s : ℝ => f (s • x)) t = 0) (x : E) :
    f x = ∑ j ∈ Finset.range (d+1), ((j.factorial : ℝ)⁻¹) •
      iteratedFDeriv ℝ j f 0 (fun _ => x) := by
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight x
  let g := f ∘ L
  have hs : ContDiff ℝ ∞ g := smooth.comp L.contDiff
  let I := uIcc (0:ℝ) 1
  have unique : UniqueDiffOn ℝ I := uniqueDiffOn_uIcc zero_ne_one
  have line (j : ℕ) (t : ℝ) (ht : t ∈ I) :
      iteratedDerivWithin j g I t = iteratedFDeriv ℝ j f (t • x) (fun _ => x) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv unique ((hs.of_le (by simp)).contDiffAt) ht]
    exact iteratedDeriv_ray smooth x j t
  have rem := taylor_integral_remainder (n := d) (x₀ := (0:ℝ)) (x := 1) ((hs.of_le (by simp)).contDiffOn)
  have iz : (∫ t in (0:ℝ)..1, ((1-t)^d / (d.factorial:ℝ)) • iteratedDerivWithin (d+1) g I t) = 0 := by
    calc
      _ = ∫ _t in (0:ℝ)..1, (0:F) := intervalIntegral.integral_congr ?_
      _ = 0 := by simp
    intro t ht
    change ((1-t)^d / (d.factorial:ℝ)) • iteratedDerivWithin (d+1) g I t = 0
    rw [iteratedDerivWithin_eq_iteratedDeriv unique ((hs.of_le (by simp)).contDiffAt) ht]
    change _ • iteratedDeriv (d+1) (fun s : ℝ => f (s • x)) t = 0
    rw [vanish,smul_zero]
  change g 1 - taylorWithinEval g d I 0 1 = _ at rem
  rw [iz,sub_eq_zero,taylor_within_apply] at rem
  have at0 : (0:ℝ) ∈ I := left_mem_uIcc
  simpa only [g,Function.comp_apply,L,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,
    one_smul,sub_zero,one_pow,mul_one,line _ _ at0,zero_smul] using rem

end ThermalCrystals.Ground.HarmonicGrowth
