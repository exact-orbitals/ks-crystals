module

public import ThermalCrystals.Ground.GaussianCharacterZero
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import ThermalCrystals.Defs

/-!
# Uniqueness from polynomial moments

The characteristic functions of the positive and negative part of a signed Gaussian density
determine it.
-/

@[expose] public noncomputable section

open MeasureTheory MvPolynomial
open scoped InnerProductSpace ENNReal

namespace ThermalCrystals.Ground

private theorem signedOfReal_toReal (x : ℝ) :
    (ENNReal.ofReal x).toReal - (ENNReal.ofReal (-x)).toReal = x := by
  rcases le_or_gt 0 x with h | h
  · simp [ENNReal.toReal_ofReal h, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h)]
  · rw [ENNReal.ofReal_of_nonpos h.le, ENNReal.toReal_zero,
      ENNReal.toReal_ofReal (neg_nonneg.mpr h.le), zero_sub, neg_neg]

private theorem charFun_density_smul
    {μ : Measure Phys} {w : Phys → ℝ≥0∞} (hw : AEMeasurable w μ)
    (hfinite : ∀ᵐ x ∂μ, w x < ∞) (t : Phys) :
    charFun (μ.withDensity w) t =
      ∫ x, (w x).toReal • Complex.exp ((⟪x, t⟫_ℝ : ℂ) * Complex.I) ∂μ := by
  rw [charFun, integral_withDensity_eq_integral_toReal_smul₀ hw hfinite]

private theorem charFun_density_smul_integrable
    {μ : Measure Phys} {w : Phys → ℝ≥0∞} [IsFiniteMeasure (μ.withDensity w)]
    (hw : AEMeasurable w μ) (hfinite : ∀ᵐ x ∂μ, w x < ∞) (t : Phys) :
    Integrable (fun x => (w x).toReal • Complex.exp ((⟪x, t⟫_ℝ : ℂ) * Complex.I)) μ := by
  have hc : Continuous (fun x : Phys => Complex.exp ((⟪x, t⟫_ℝ : ℂ) * Complex.I)) := by
    fun_prop
  have hi : Integrable (fun x : Phys => Complex.exp ((⟪x, t⟫_ℝ : ℂ) * Complex.I))
      (μ.withDensity w) := by
    refine (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    simp [Complex.norm_exp, Complex.mul_re]
  exact (integrable_withDensity_iff_integrable_smul₀' hw hfinite).1 hi

/-- A real Gaussian `L²` function orthogonal to all polynomials is zero almost everywhere. -/
theorem gaussianPolynomial_orthogonal_ae_zero {h : Phys → ℝ}
    (hh : MemLp h 2 degreeGaussianMeasure)
    (horth : ∀ q : MvPolynomial (Fin 3) ℝ,
      (∫ x, h x * eval (fun i => x i) q ∂degreeGaussianMeasure) = 0) :
    h =ᵐ[degreeGaussianMeasure] (fun _ => 0) := by
  let μ := degreeGaussianMeasure
  let p (x : Phys) := ENNReal.ofReal (h x)
  let n (x : Phys) := ENNReal.ofReal (-h x)
  let : IsFiniteMeasure μ := degreeGaussianMeasure_finite
  have hL1 : Integrable h μ := hh.integrable (by norm_num)
  let : IsFiniteMeasure (μ.withDensity p) := isFiniteMeasure_withDensity_ofReal
      hL1.hasFiniteIntegral
  let : IsFiniteMeasure (μ.withDensity n) := isFiniteMeasure_withDensity_ofReal
      hL1.neg.hasFiniteIntegral
  have hp : AEMeasurable p μ := hL1.aemeasurable.ennreal_ofReal
  have hn : AEMeasurable n μ := hL1.neg.aemeasurable.ennreal_ofReal
  have hpf : ∀ᵐ x ∂μ, p x < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hnf : ∀ᵐ x ∂μ, n x < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hChar : charFun (μ.withDensity p) = charFun (μ.withDensity n) := by
    funext t
    rw [charFun_density_smul hp hpf, charFun_density_smul hn hnf]
    let e (x : Phys) := Complex.exp ((⟪x, t⟫_ℝ : ℂ) * Complex.I)
    change (∫ x, (p x).toReal • e x ∂μ) = ∫ x, (n x).toReal • e x ∂μ
    apply sub_eq_zero.mp
    rw [← integral_sub (charFun_density_smul_integrable hp hpf t)
      (charFun_density_smul_integrable hn hnf t)]
    calc
      _ = ∫ x, (h x : ℂ) * e x ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        change (p x).toReal • e x - (n x).toReal • e x = (h x : ℂ) * e x
        rw [← sub_smul, show (p x).toReal - (n x).toReal = h x from signedOfReal_toReal (h x)]
        rfl
      _ = _ := gaussianCharacter_integral_eq_zero hh horth t
  have hMeasure := Measure.ext_of_charFun hChar
  have hAE : p =ᵐ[μ] n := (withDensity_eq_iff_of_sigmaFinite hp hn).mp hMeasure
  filter_upwards [hAE] with x hx
  rw [← signedOfReal_toReal (h x)]
  change (p x).toReal - (n x).toReal = 0
  rw [hx, sub_self]

end ThermalCrystals.Ground
