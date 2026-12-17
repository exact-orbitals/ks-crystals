import ThermalCrystals.Ground.LogShellInterpolation
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # The Hilbert-valued interpolation inequality on the line -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace ThermalCrystals.Ground

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem test_inner_integrable {f g : ℝ → H} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) : Integrable (fun x => inner ℝ (f x) (g x)) := by
  apply (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx,hy]

private theorem test_inner_eq {f g : ℝ → H} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) : (∫ x, inner ℝ (f x) (g x)) = inner ℝ (hf.toLp f) (hg.toLp g) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx,hy]

/-- The squared L² norm of the given representative equals its integrated squared norm. -/
theorem logShell_lpNorm_sq {F : ℝ → H} (hF : MemLp F 2 volume) :
    lpNorm F 2 volume ^ 2 = ∫ x, ‖F x‖^2 := by
  simpa only [real_inner_self_eq_norm_sq, Lp.norm_toLp, toReal_eLpNorm] using (test_inner_eq hF hF).symm

/-- Integration by parts and Cauchy–Schwarz for three successive Hilbert-valued
derivatives. All norms are L² in the same real coordinate. -/
theorem logShell_three_derivatives {f g h : ℝ → H}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (hh : MemLp h 2 volume)
    (df : ∀ x, HasDerivAt f (g x) x) (dg : ∀ x, HasDerivAt g (h x) x) :
    lpNorm g 2 volume ^ 2 ≤ lpNorm f 2 volume * lpNorm h 2 volume := by
  have derivF (x : ℝ) : fderiv ℝ f x 1 = g x := (fderiv_apply_one_eq_deriv.trans (df x).deriv)
  have derivG (x : ℝ) : fderiv ℝ g x 1 = h x := (fderiv_apply_one_eq_deriv.trans (dg x).deriv)
  let B : H →L[ℝ] H →L[ℝ] ℝ := innerSL ℝ
  have hB (x y : H) : B x y = inner ℝ x y := rfl
  have pair := integral_bilinear_fderiv_right_eq_neg_left_of_integrable (μ := (volume : Measure ℝ))
    (B := B) (v := (1 : ℝ)) (f := f) (g := g)
    (by simpa only [derivF, hB] using test_inner_integrable hg hg)
    (by simpa only [derivG, hB] using test_inner_integrable hf hh)
    (test_inner_integrable hf hg) (fun x _ => (df x).differentiableAt) (fun x _ => (dg x).differentiableAt)
  simp only [hB, derivF, derivG, test_inner_eq hf hh, test_inner_eq hg hg] at pair
  have np := congrArg norm pair
  rw [norm_neg, real_inner_self_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg _)] at np
  have result := np.symm.le.trans (norm_inner_le_norm (𝕜 := ℝ) (hf.toLp f) (hh.toLp h))
  simpa only [Lp.norm_toLp, toReal_eLpNorm] using result

/-- Interpolation of a global smooth physical derivative tower, with no boundary terms. -/
theorem logShell_smooth_interpolation (F : ℕ → ℝ → H) {p i : ℕ} (hp : 0 < p) (hi : i ≤ p)
    (hLp : ∀ j, j ≤ p → MemLp (F j) 2 (volume : Measure ℝ))
    (hD : ∀ j, j < p → ∀ s, HasDerivAt (F j) (F (j+1) s) s) :
    lpNorm (F i) 2 volume ≤ (lpNorm (F 0) 2 volume)^(1-(i:ℝ)/p) *
      (lpNorm (F p) 2 volume)^((i:ℝ)/p) := by
  apply logShell_interpolate_norms (fun j => lpNorm (F j) 2 volume) hp hi (fun _ => lpNorm_nonneg)
  intro m hm
  exact logShell_three_derivatives (hLp m (by omega)) (hLp (m+1) (by omega))
    (hLp (m+2) hm) (hD m (by omega)) (hD (m+1) (by omega))

end ThermalCrystals.Ground
