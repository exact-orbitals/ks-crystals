import ThermalCrystals.Ground.HarmonicTangent.Classification
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

noncomputable section
namespace ThermalCrystals.Ground.HarmonicTangent

set_option maxHeartbeats 800000

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped Laplacian ContDiff Convolution InnerProductSpace ENNReal Topology BigOperators

lemma norm_eval_polynomial_le {N : ℕ} (p : MvPolynomial (Fin 3) ℂ)
    (hp : p.totalDegree ≤ N) (x : Space) :
    ‖MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) p‖ ≤
      (∑ d ∈ p.support, ‖p.coeff d‖) * (1 + ‖x‖) ^ N := by
  rw [MvPolynomial.eval_eq]
  calc
    _ ≤ ∑ d ∈ p.support, ‖p.coeff d * ∏ i ∈ d.support, (x i : ℂ) ^ d i‖ :=
      norm_sum_le _ _
    _ = ∑ d ∈ p.support, ‖p.coeff d‖ * ∏ i ∈ d.support, ‖x i‖ ^ d i := by
      apply Finset.sum_congr rfl
      intro d hd
      simp [norm_mul, norm_prod, norm_pow]
    _ ≤ ∑ d ∈ p.support, ‖p.coeff d‖ * (1 + ‖x‖) ^ N := by
      apply Finset.sum_le_sum
      intro d hd
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have hdeg : (∑ i ∈ d.support, d i) ≤ N := by
        exact (Finset.le_sup (f := fun d : Fin 3 →₀ ℕ => ∑ i ∈ d.support, d i) hd).trans hp
      calc
        (∏ i ∈ d.support, ‖x i‖ ^ d i) ≤ ∏ i ∈ d.support, (1 + ‖x‖) ^ d i := by
          apply Finset.prod_le_prod₀
          · intro i hi
            positivity
          · intro i hi
            apply pow_le_pow_left₀ (norm_nonneg _)
            exact (PiLp.norm_apply_le x i).trans (by linarith [norm_nonneg x])
        _ = (1 + ‖x‖) ^ (∑ i ∈ d.support, d i) := by
          rw [Finset.prod_pow_eq_pow_sum]
        _ ≤ _ := pow_le_pow_right₀ (by linarith [norm_nonneg x]) hdeg
    _ = (∑ d ∈ p.support, ‖p.coeff d‖) * (1 + ‖x‖) ^ N := by
      rw [Finset.sum_mul]

lemma pow_div_factorial_le_exp {t : ℝ} (ht : 0 ≤ t) (N : ℕ) :
    t ^ N / (N.factorial : ℝ) ≤ Real.exp t := by
  have hs : Summable (fun n : ℕ => t ^ n / (n.factorial : ℝ)) :=
    NormedSpace.expSeries_div_summable t
  have hle := hs.le_tsum N (fun j _ => by positivity)
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div] at *
  exact hle

lemma exists_polynomial_exp_bound (N : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 0 ≤ r →
      C * (1 + r) ^ N * Real.exp (-r ^ 2 / 2) ≤ K * Real.exp (-r ^ 2 / 4) := by
  let K₂ := (2 : ℝ) ^ N * 4 ^ N * (N.factorial : ℝ)
  let K₀ := max (3 ^ N) K₂
  refine ⟨C * K₀, by positivity, fun r hr => ?_⟩
  let t := r ^ 2 / 4
  have ht : 0 ≤ t := by positivity
  have hexp : Real.exp (-r ^ 2 / 2) = Real.exp (-t) * Real.exp (-t) := by
    rw [← Real.exp_add]
    apply congrArg Real.exp
    dsimp [t]
    ring
  by_cases hr2 : r ≤ 2
  · have hpow : (1 + r) ^ N ≤ 3 ^ N := by
      apply pow_le_pow_left₀ (by positivity)
      linarith
    have hK : (3 : ℝ) ^ N ≤ K₀ := le_max_left _ _
    calc
      C * (1 + r) ^ N * Real.exp (-r ^ 2 / 2) ≤
          C * 3 ^ N * Real.exp (-r ^ 2 / 2) := by gcongr
      _ ≤ C * K₀ * Real.exp (-r ^ 2 / 4) := by
        have he : Real.exp (-r ^ 2 / 2) ≤ Real.exp (-r ^ 2 / 4) := by
          rw [Real.exp_le_exp]
          nlinarith [sq_nonneg r]
        gcongr
  · have hr2' : 2 ≤ r := le_of_not_ge hr2
    have hr1 : 1 ≤ r := by linarith
    have hseries : t ^ N ≤ (N.factorial : ℝ) * Real.exp t := by
      have hs := pow_div_factorial_le_exp ht N
      have hfac : 0 < (N.factorial : ℝ) := by positivity
      have hs' := (div_le_iff₀ hfac).mp hs
      nlinarith
    have hrN : r ^ N ≤ r ^ (2 * N) := by
      rw [show 2 * N = N + N by omega, pow_add]
      exact le_mul_of_one_le_right (pow_nonneg hr N) (one_le_pow₀ hr1)
    have ht4 : (4 : ℝ) * t = r ^ 2 := by dsimp [t]; ring
    have htp : (4 : ℝ) ^ N * t ^ N = (r ^ 2) ^ N := by
      rw [← mul_pow, ht4]
    have hlarge : (2 * r) ^ N ≤ K₂ * Real.exp t := by
      calc
        (2 * r) ^ N = 2 ^ N * r ^ N := by rw [mul_pow]
        _ ≤ 2 ^ N * r ^ (2 * N) := by gcongr
        _ = 2 ^ N * ((4 : ℝ) ^ N * t ^ N) := by rw [htp, pow_mul]
        _ ≤ 2 ^ N * (4 ^ N * ((N.factorial : ℝ) * Real.exp t)) := by gcongr
        _ = K₂ * Real.exp t := by dsimp [K₂]; ring
    have hK : K₂ ≤ K₀ := le_max_right _ _
    have hpow : (1 + r) ^ N ≤ (2 * r) ^ N := by
      apply pow_le_pow_left₀ (by positivity)
      linarith
    rw [hexp]
    calc
      C * (1 + r) ^ N * (Real.exp (-t) * Real.exp (-t)) ≤
          C * (2 * r) ^ N * (Real.exp (-t) * Real.exp (-t)) := by gcongr
      _ ≤ C * (K₂ * Real.exp t) * (Real.exp (-t) * Real.exp (-t)) := by gcongr
      _ = C * K₂ * Real.exp (-t) := by
        simp_rw [Real.exp_neg]
        field_simp [Real.exp_ne_zero t]
        <;> ring
      _ ≤ C * K₀ * Real.exp (-t) := by gcongr
      _ = C * K₀ * Real.exp (-r ^ 2 / 4) := by
        apply congrArg (fun z : ℝ => C * K₀ * Real.exp z)
        dsimp [t]
        ring

lemma integrable_gaussian_eval (p : MvPolynomial (Fin 3) ℂ) :
    Integrable (fun x : Space => Real.exp (-‖x‖ ^ 2 / 2) *
      MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) p) volume := by
  let N := p.totalDegree
  let C := ∑ d ∈ p.support, ‖p.coeff d‖
  have hC : 0 ≤ C := by positivity
  obtain ⟨K, hK, hbound⟩ := exists_polynomial_exp_bound N hC
  have hc : Integrable (fun x : Space => Complex.exp (-(1 / 4 : ℂ) * ‖x‖ ^ 2)) := by
    have hc0 := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Space)
      (b := (1 / 4 : ℂ)) (by norm_num) 0 0
    simpa only [inner_zero_left, zero_mul, add_zero] using hc0
  have hr : Integrable (fun x : Space => Real.exp (-‖x‖ ^ 2 / 4)) := by
    have hi := Complex.reCLM.integrable_comp hc
    convert hi using 1
    ext x
    rw [show (-(1 / 4 : ℂ) * ‖x‖ ^ 2) = ((-‖x‖ ^ 2 / 4 : ℝ) : ℂ) by
      push_cast
      ring]
    rw [← Complex.ofReal_exp]
    exact (Complex.ofReal_re _).symm
  have hKint : Integrable (fun x : Space => K * Real.exp (-‖x‖ ^ 2 / 4)) := hr.const_mul K
  apply hKint.mono'
  · have heval : Continuous (fun x : Space =>
        MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) p) := by
      rw [show (fun x : Space => MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) p) =
          (fun x => ∑ d ∈ p.support, p.coeff d * ∏ i ∈ d.support, (x i : ℂ) ^ d i) by
        funext x
        exact MvPolynomial.eval_eq _ _]
      generalize p.support = s
      induction s using Finset.induction_on with
      | empty => exact continuous_const
      | @insert d s hd ih =>
        simp only [Finset.sum_insert hd]
        apply Continuous.add
        · apply Continuous.mul continuous_const
          generalize d.support = u
          induction u using Finset.induction_on with
          | empty => exact continuous_const
          | @insert i s hi iH =>
            simp only [Finset.prod_insert hi]
            exact (by fun_prop : Continuous fun x : Space => (x i : ℂ) ^ d i).mul iH
        · exact ih
    have hgauss : AEStronglyMeasurable (fun x : Space =>
        (Real.exp (-‖x‖ ^ 2 / 2) : ℂ)) := by fun_prop
    exact hgauss.mul heval.aestronglyMeasurable
  · filter_upwards with x
    have hp := norm_eval_polynomial_le p (le_refl N) x
    have hexp : 0 ≤ Real.exp (-‖x‖ ^ 2 / 2) := (Real.exp_pos _).le
    have hmul := mul_le_mul_of_nonneg_left hp hexp
    have hb := hbound ‖x‖ (norm_nonneg x)
    calc
      ‖Real.exp (-‖x‖ ^ 2 / 2) * MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) p‖ ≤
          Real.exp (-‖x‖ ^ 2 / 2) * (C * (1 + ‖x‖) ^ N) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hexp]
        exact hmul
      _ ≤ K * Real.exp (-‖x‖ ^ 2 / 4) := by
        convert hb using 1 <;> ring

end ThermalCrystals.Ground.HarmonicTangent
