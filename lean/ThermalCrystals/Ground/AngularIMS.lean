module

public import ThermalCrystals.Ground.AngularEnergy
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.Basic

/-! # Polarized localization for the tagged kinetic energy -/

@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.ColumnRegularity

/-- The kinetic pairing with the derivative of the squared localization. The bounded
spectator operator is independent of the tag derivative in this identity. -/
theorem angular_localization_pair {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (J : H →L[ℂ] H) (v dv : H) (g dg : ℝ) :
    (inner ℂ ((2*g*dg:ℝ) • J.adjoint (J v) + g^2 • J.adjoint (J dv)) dv).re =
      ‖dg • J v + g • J dv‖^2 - dg^2*‖J v‖^2 := by
  let := InnerProductSpace.rclikeToReal ℂ H
  have h (q : ℝ) (u w : H) : (inner ℂ (q • u) w).re = q * (inner ℂ u w).re := by
    rw [← Complex.coe_smul,inner_smul_left]
    simp
  rw [inner_add_left,Complex.add_re,h,h,J.adjoint_inner_left,J.adjoint_inner_left,
    @norm_add_sq_real H,real_inner_smul_left,real_inner_smul_right]
  rw [show (inner ℂ (J dv) (J dv)).re = ‖J dv‖^2 from @inner_self_eq_norm_sq ℂ H _ _ _ (J dv)]
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  change _ = _ + 2 * (dg * (g * (inner ℂ (J v) (J dv)).re)) + _ - _
  ring

/-- Integrated kinetic localization from the original energy-domain derivative; the
two derivative terms of the bounded multiplier lie in L² before testing the equation. -/
theorem angular_localization_kinetic {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (J : H →L[ℂ] H)
    (v dv : Ω → H) (g dg : Ω → ℝ) (hv : MemLp v 2 μ) (hdv : MemLp dv 2 μ)
    (hg : MemLp g ∞ μ) (hdg : MemLp dg ∞ μ) :
    (∫ x, (inner ℂ ((2*g x*dg x) • J.adjoint (J (v x))+(g x)^2 • J.adjoint (J (dv x))) (dv x)).re ∂μ) =
      (∫ x, ‖dg x • J (v x)+g x • J (dv x)‖^2 ∂μ) - ∫ x, ‖dg x • J (v x)‖^2 ∂μ := by
  have h₁ : MemLp (fun x => dg x • J (v x)) 2 μ := hdg.smul (J.comp_memLp' hv)
  have h₂ : MemLp (fun x => g x • J (dv x)) 2 μ := hg.smul (J.comp_memLp' hdv)
  have hi : Integrable (fun x => ‖dg x • J (v x)+g x • J (dv x)‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (h₁.add h₂).aestronglyMeasurable).mp (h₁.add h₂)
  have hj : Integrable (fun x => ‖dg x • J (v x)‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm h₁.aestronglyMeasurable).mp h₁
  rw [←integral_sub hi hj]
  apply integral_congr_ae
  filter_upwards with x
  simpa only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] using angular_localization_pair J (v x) (dv x) (g x) (dg x)

/-- Sharp radial Young inequality leaves exactly the product of the radial weight
exponent and the angular Hardy constant as coefficient of the inverse-square energy. -/
theorem angular_ims_split {a b D U V : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hD : 0 ≤ D) (h : D ≤ a*U+V) :
    D^2 ≤ a*b*U^2 + b/(b-a)*V^2 := by
  apply (pow_le_pow_left₀ hD h 2).trans
  have hp : 0 < b-a := sub_pos.mpr hab
  have he : a*b*U^2 + b/(b-a)*V^2 - (a*U+V)^2 =
      a/(b-a)*((b-a)*U-V)^2 := by field_simp; ring
  linarith only [he,mul_nonneg (div_nonneg ha hp.le) (sq_nonneg ((b-a)*U-V))]

/-- The derivative of a regularized weight and any differentiable radial mask.
Only the second term uses the chart transition. The bound includes the unweighted case. -/
theorem angularWeight_cutoff_deriv_sq {a b δ r : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hδ : 0 < δ) (hr : 0 < r) {χ : ℝ → ℝ} (hχ : DifferentiableAt ℝ χ r) :
    (deriv (fun t => angularWeight a δ t * χ t) r)^2 ≤
      a*b*(angularWeight a δ r*χ r/r)^2 + b/(b-a)*(angularWeight a δ r*deriv χ r)^2 := by
  let w := angularWeight a δ r
  have hw : 0 ≤ w := (angularWeight_pos a hδ r).le
  have hs := angular_ims_split (D := |deriv (fun t => angularWeight a δ t*χ t) r|)
    (U := w*|χ r|/r) (V := w*|deriv χ r|) ha hab (abs_nonneg _) (by
      rw [deriv_fun_mul (angularWeight_deriv a hδ r).differentiableAt hχ]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg hw]
      have hm := mul_le_mul_of_nonneg_right (angularWeight_deriv_le ha hδ hr) (abs_nonneg (χ r))
      dsimp only [w]
      linarith only [show |deriv (angularWeight a δ) r| * |χ r| ≤ a*(angularWeight a δ r*|χ r|/r) by
        convert hm using 1; ring])
  simpa only [sq_abs,div_pow,mul_pow,w] using hs

end ThermalCrystals.Ground.ColumnRegularity
