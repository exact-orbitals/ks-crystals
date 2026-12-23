module

public import ThermalCrystals.Ground.GaussianExponentialExchange
public import ThermalCrystals.Ground.GaussianPolynomialMoments
public import ThermalCrystals.Defs

/-!
# Fourier characters and polynomial moments
-/

@[expose] public noncomputable section

open MeasureTheory MvPolynomial
open scoped InnerProductSpace ENNReal

namespace ThermalCrystals.Ground

/-- The polynomial representing the real inner product with the Fourier vector. -/
private def gaussianLinearPolynomial (t : Phys) : MvPolynomial (Fin 3) ℝ :=
  ∑ i : Fin 3, C (t i) * X i

private theorem gaussianLinearPolynomial_eval (x t : Phys) :
    eval (fun i => x i) (gaussianLinearPolynomial t) = ⟪x, t⟫_ℝ := by
  simp [gaussianLinearPolynomial, PiLp.inner_apply, RCLike.inner_apply]

/-- The imaginary argument of a Fourier character. -/
private def gaussianCharacterArgument (t x : Phys) : ℂ :=
  (⟪x, t⟫_ℝ : ℂ) * Complex.I

private theorem gaussianCharacterArgument_norm_le (t x : Phys) :
    ‖gaussianCharacterArgument t x‖ ≤ ‖t‖ * ‖x‖ := by
  rw [gaussianCharacterArgument, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    mul_comm ‖t‖ ‖x‖]
  exact norm_inner_le_norm x t

private theorem gaussianCharacterTerm_zero {h : Phys → ℝ}
    (horth : ∀ q : MvPolynomial (Fin 3) ℝ,
      (∫ x, h x * eval (fun i => x i) q ∂degreeGaussianMeasure) = 0)
    (t : Phys) (n : ℕ) :
    (∫ x, (h x : ℂ) * (gaussianCharacterArgument t x ^ n / (n.factorial : ℂ))
      ∂degreeGaussianMeasure) = 0 := by
  let q := gaussianLinearPolynomial t ^ n
  have hfun (x : Phys) :
      (h x : ℂ) * (gaussianCharacterArgument t x ^ n / (n.factorial : ℂ)) =
        (Complex.I ^ n / (n.factorial : ℂ)) * ((h x * eval (fun i => x i) q : ℝ) : ℂ) := by
    simp only [q, map_pow, gaussianLinearPolynomial_eval, Complex.ofReal_mul,
      Complex.ofReal_pow, gaussianCharacterArgument, mul_pow, div_eq_mul_inv]
    ring
  calc
    _ = ∫ x, (Complex.I ^ n / (n.factorial : ℂ)) * ((h x * eval (fun i => x i) q : ℝ) : ℂ)
        ∂degreeGaussianMeasure :=
      integral_congr_ae (ae_of_all _ hfun)
    _ = _ := by rw [integral_const_mul, integral_complex_ofReal, horth q, Complex.ofReal_zero,
      mul_zero]

/-- A Gaussian `L²` function orthogonal to all real polynomials is orthogonal to every Fourier
character. -/
theorem gaussianCharacter_integral_eq_zero {h : Phys → ℝ}
    (hh : MemLp h 2 degreeGaussianMeasure)
    (horth : ∀ q : MvPolynomial (Fin 3) ℝ,
      (∫ x, h x * eval (fun i => x i) q ∂degreeGaussianMeasure) = 0) (t : Phys) :
    (∫ x, (h x : ℂ) * Complex.exp ((⟪x, t⟫_ℝ : ℂ) * Complex.I) ∂degreeGaussianMeasure) = 0 := by
  have hc : Continuous (gaussianCharacterArgument t) := by
    unfold gaussianCharacterArgument
    fun_prop
  have ha : AEStronglyMeasurable (fun x => (h x : ℂ)) degreeGaussianMeasure :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hh.aestronglyMeasurable
  have hdom : Integrable (fun x => ‖(h x : ℂ)‖ * Real.exp ‖gaussianCharacterArgument t x‖)
      degreeGaussianMeasure := by
    refine (gaussianRadialExp_mul_integrable hh ‖t‖).mono'
      (ha.norm.mul (Real.continuous_exp.comp hc.norm).aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le),
      Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (gaussianCharacterArgument_norm_le t x))
      (abs_nonneg _)
  calc
    _ = ∑' n : ℕ, ∫ x, (h x : ℂ) * (gaussianCharacterArgument t x ^ n / (n.factorial : ℂ))
        ∂degreeGaussianMeasure :=
      integral_mul_exp_eq_tsum ha hc.aestronglyMeasurable hdom
    _ = _ := by simp only [gaussianCharacterTerm_zero horth, tsum_zero]

end ThermalCrystals.Ground
