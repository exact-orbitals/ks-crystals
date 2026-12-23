module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Polynomials and exponentials in Gaussian L²

The Gaussian measure `e^(-|x|²/2) dx` is not normalized.
-/

@[expose] public noncomputable section

open MeasureTheory MvPolynomial
open scoped ENNReal

namespace ThermalCrystals.Ground

/-- The measure `e^(-|x|²/2) dx`, without a normalizing factor. -/
def degreeGaussianMeasure : Measure (EuclideanSpace ℝ (Fin 3)) :=
  volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-(‖x‖ ^ 2) / 2)))

/-- The real functions that are square integrable for the Gaussian measure. -/
abbrev GaussianL2 := Lp ℝ 2 degreeGaussianMeasure

theorem gaussianPolynomial_hasTemperateGrowth (q : MvPolynomial (Fin 3) ℝ) :
    Function.HasTemperateGrowth
      (fun x : EuclideanSpace ℝ (Fin 3) => eval (fun i => x i) q) := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    simpa only [eval_C] using
      (Function.HasTemperateGrowth.const c :
        Function.HasTemperateGrowth (fun _ : EuclideanSpace ℝ (Fin 3) => c))
  | add p q hp hq =>
    simp only [eval_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [eval_mul, eval_X]
    exact hp.mul (EuclideanSpace.proj i).hasTemperateGrowth

private theorem gaussian_exp_quarter_integrable :
    Integrable (fun x : EuclideanSpace ℝ (Fin 3) => Real.exp (-(‖x‖ ^ 2) / 4)) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (b := ((1 / 4 : ℝ) : ℂ)) (by norm_num) 0 (0 : EuclideanSpace ℝ (Fin 3))
  refine h.norm.congr (ae_of_all _ fun x => ?_)
  simp only [zero_mul, add_zero, Complex.norm_exp, Complex.mul_re,
    Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, ← Complex.ofReal_pow]
  congr 1
  ring

/-- Polynomial growth costs only a constant when a Gaussian is widened. -/
private theorem gaussian_sq_absorb_polynomial
    (k : ℕ) {C : ℝ} {u t : ℝ}
    (h : |u| ≤ C * (1 + t) ^ k) :
    Real.exp (-t ^ 2 / 2) * u ^ 2 ≤
      (C ^ 2 * 8 ^ k * k.factorial * Real.exp (1 / 4)) * Real.exp (-t ^ 2 / 4) := by
  have hbase : (1 + t) ^ 2 ≤ 8 * ((1 + t ^ 2) / 4) := by nlinarith [sq_nonneg (t - 1)]
  have hpow := pow_le_pow_left₀ (sq_nonneg (1 + t)) hbase k
  rw [mul_pow] at hpow
  have hseries := Real.pow_div_factorial_le_exp (x := (1 + t ^ 2) / 4) (by positivity) k
  have hfact : (0 : ℝ) < k.factorial := by positivity
  have hx := (div_le_iff₀ hfact).mp hseries
  have hs : u ^ 2 ≤ C ^ 2 * (1 + t) ^ (2 * k) := by
    have hh := pow_le_pow_left₀ (abs_nonneg u) h 2
    rwa [sq_abs, mul_pow, ← pow_mul, Nat.mul_comm k 2] at hh
  calc
    _ ≤ Real.exp (-t ^ 2 / 2) * (C ^ 2 * (1 + t) ^ (2 * k)) :=
      mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le
    _ ≤ Real.exp (-t ^ 2 / 2) * (C ^ 2 * (8 ^ k * ((1 + t ^ 2) / 4) ^ k)) := by
      rw [pow_mul]
      gcongr
    _ ≤ Real.exp (-t ^ 2 / 2) *
        (C ^ 2 * (8 ^ k * (Real.exp ((1 + t ^ 2) / 4) * k.factorial))) := by
      gcongr
    _ = _ := by
      calc
        _ = C ^ 2 * 8 ^ k * k.factorial *
            (Real.exp (-t ^ 2 / 2) * Real.exp ((1 + t ^ 2) / 4)) := by ring
        _ = _ := by rw [← Real.exp_add]; rw [show -t ^ 2 / 2 + (1 + t ^ 2) / 4 =
            1 / 4 + -t ^ 2 / 4 by ring, Real.exp_add]; ring

/-- Every polynomial is in Gaussian `L²`. -/
theorem gaussianPolynomial_memLp (q : MvPolynomial (Fin 3) ℝ) :
    MemLp (fun x : EuclideanSpace ℝ (Fin 3) => eval (fun i => x i) q) 2
      degreeGaussianMeasure := by
  have ht := gaussianPolynomial_hasTemperateGrowth q
  have hc := ht.1.continuous
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2
  unfold degreeGaussianMeasure
  have hm : Measurable (fun x : EuclideanSpace ℝ (Fin 3) =>
      ENNReal.ofReal (Real.exp (-(‖x‖ ^ 2) / 2))) :=
    Measurable.ennreal_ofReal (by fun_prop)
  rw [integrable_withDensity_iff_integrable_smul' hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  obtain ⟨k, C, _, hb⟩ := ht.norm_iteratedFDeriv_le_uniform 0
  let D : ℝ := C ^ 2 * 8 ^ k * k.factorial * Real.exp (1 / 4)
  refine (gaussian_exp_quarter_integrable.const_mul D).mono'
    (Continuous.aestronglyMeasurable ?_) (ae_of_all _ fun x => ?_)
  · simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
    fun_prop
  · simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    refine gaussian_sq_absorb_polynomial k ?_
    simpa [Real.norm_eq_abs] using hb 0 (le_refl 0) x

/-- The Gaussian measure is finite. -/
theorem degreeGaussianMeasure_finite : IsFiniteMeasure degreeGaussianMeasure := by
  constructor
  have h : MemLp (fun _ : EuclideanSpace ℝ (Fin 3) => (1 : ℝ)) 2 degreeGaussianMeasure := by
    simpa only [map_one] using gaussianPolynomial_memLp (1 : MvPolynomial (Fin 3) ℝ)
  exact ((memLp_const_iff (μ := degreeGaussianMeasure) (c := (1 : ℝ))
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top).mp h).resolve_left
    one_ne_zero

/-- Every radial exponential `e^(a |x|)` is in Gaussian `L²`. -/
theorem gaussianRadialExp_memLp (a : ℝ) :
    MemLp (fun x : EuclideanSpace ℝ (Fin 3) => Real.exp (a * ‖x‖)) 2 degreeGaussianMeasure := by
  have hc : Continuous (fun x : EuclideanSpace ℝ (Fin 3) => Real.exp (a * ‖x‖)) := by fun_prop
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2
  unfold degreeGaussianMeasure
  have hm : Measurable (fun x : EuclideanSpace ℝ (Fin 3) =>
      ENNReal.ofReal (Real.exp (-(‖x‖ ^ 2) / 2))) :=
    Measurable.ennreal_ofReal (by fun_prop)
  rw [integrable_withDensity_iff_integrable_smul' hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine (gaussian_exp_quarter_integrable.const_mul (Real.exp (4 * a ^ 2))).mono'
    (Continuous.aestronglyMeasurable ?_) (ae_of_all _ fun x => ?_)
  · simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
    fun_prop
  · simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    push_cast
    nlinarith [sq_nonneg (‖x‖ - 4 * a)]

/-- A Gaussian `L²` function times a radial exponential is integrable. -/
theorem gaussianRadialExp_mul_integrable {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : MemLp f 2 degreeGaussianMeasure) (a : ℝ) :
    Integrable (fun x => |f x| * Real.exp (a * ‖x‖)) degreeGaussianMeasure := by
  have h : MemLp (fun x => |f x|) 2 degreeGaussianMeasure := by
    simpa only [Real.norm_eq_abs] using hf.norm
  exact MeasureTheory.MemLp.integrable_mul (p := 2) (q := 2) h (gaussianRadialExp_memLp a)

end ThermalCrystals.Ground
