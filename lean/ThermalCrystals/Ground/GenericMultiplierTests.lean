import ThermalCrystals.Ground.GenericMultiplierCutoffs

/-! # Moment estimates from bounded smooth separated multiplier tests -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal ContDiff
namespace ThermalCrystals.Ground.ColumnEngine

private theorem bracket_ge_one (x : ℝ) : 1 ≤ fieldBracket x := by
  apply (Real.le_sqrt (by positivity) (by positivity)).mpr
  nlinarith [sq_nonneg x]

/-- The squared value and derivative envelope of a bounded scalar factor. -/
def factorBudget (p : ℝ → ℝ) (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((|p x|+|deriv p x|)^2)

/-- Testing a field component against bounded localized functions of `log ⟨M⟩` and `log S`.
The signed multiplier on the second test is `M/⟨M⟩`; its pairing against `M` produces the
nonnegative left side. The derivatives of both test factors appear on the padded chart. -/
def BoundedFieldPairing {Ω ι : Type*} [MeasurableSpace Ω] (μ : ι → ℕ → Measure Ω)
    (M S : ι → Ω → ℝ) (depth : ℕ) : Prop :=
  ∃ K : ℝ≥0, ∀ i j, j < depth → ∀ p q : ℝ → ℝ, ContDiff ℝ ∞ p → HasCompactSupport p →
    ContDiff ℝ ∞ q → HasCompactSupport q →
    (∫⁻ w, ENNReal.ofReal ((M i w)^2 / fieldBracket (M i w)) *
      ENNReal.ofReal ((p (Real.log (fieldBracket (M i w))))^2) *
      ENNReal.ofReal ((q (Real.log (S i w)))^2) ∂μ i j) ≤ K *
      ∫⁻ w, ENNReal.ofReal (S i w) * factorBudget p (Real.log (fieldBracket (M i w))) *
        factorBudget q (Real.log (S i w)) ∂μ i (j+1)

private theorem exp_half_log_sq {x : ℝ} (hx : 0 < x) (n : ℕ) :
    (Real.exp ((n:ℝ)*Real.log x/2))^2 = x^n := by
  rw [sq,←Real.exp_add,show (n:ℝ)*Real.log x/2 + n*Real.log x/2 = n*Real.log x by ring,
    Real.exp_nat_mul,Real.exp_log hx]

private theorem factorBudget_le {C : ℝ}
    (h : ∀ n T s, |deriv (momentFactor T n) s| ≤ (C+(n:ℝ)/2)*Real.exp ((n:ℝ)*s/2))
    (n T : ℕ) {x : ℝ} (hx : 0 < x) :
    factorBudget (momentFactor T n) (Real.log x) ≤ ENNReal.ofReal ((1+C+n/2)^2) * ENNReal.ofReal x^n := by
  let s := Real.log x
  have hp := add_le_add (momentFactor_abs_le T n s) (h n T s)
  have hsum : |momentFactor T n s|+|deriv (momentFactor T n) s| ≤
      (1+C+n/2)*Real.exp ((n:ℝ)*s/2) := by linarith
  have hn := pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (abs_nonneg _)) hsum 2
  rw [mul_pow,exp_half_log_sq hx] at hn
  exact (ENNReal.ofReal_le_ofReal hn).trans_eq (by rw [ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_pow hx.le])

/-- Uniform in observations and columns, with one mask padding per field-power increment. -/
theorem multiplierMoments_of_boundedFieldPairing {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : ι → ℕ → Measure Ω) (M S : ι → Ω → ℝ)
    (hM : ∀ i, Measurable (M i)) (hS : ∀ i, Measurable (S i)) (hs : ∀ i w, 1 ≤ S i w)
    (depth : ℕ) (count : ∀ b j, j ≤ depth → ∃ C : ℝ≥0, ∀ i,
      (∫⁻ w, ENNReal.ofReal (S i w)^b ∂μ i j) ≤ C)
    (hpair : BoundedFieldPairing μ M S depth) : ∀ n b j, j+n ≤ depth → ∃ C : ℝ≥0, ∀ i,
      (∫⁻ w, multiplierDensity (M i) (S i) n b w ∂μ i j) ≤ C := by
  apply multiplierMoments_of_truncatedPairing μ M S hM hS depth count
  obtain ⟨K,hK⟩ := hpair
  obtain ⟨D,hD,hder⟩ := momentFactor_deriv_bound
  intro n b j hj
  let C (m : ℕ) : ℝ≥0 := ((1+D+(m:ℝ)/2)^2).toNNReal
  refine ⟨K*(C n*C b),fun i T => ?_⟩
  have hcore (w : Ω) (hw : w ∈ multiplierCore (M i) (S i) T) :
      multiplierPairDensity (M i) (S i) n b w = ENNReal.ofReal ((M i w)^2 / fieldBracket (M i w)) *
        ENNReal.ofReal ((momentFactor T n (Real.log (fieldBracket (M i w))))^2) *
        ENNReal.ofReal ((momentFactor T b (Real.log (S i w)))^2) := by
    have hR := bracket_ge_one (M i w)
    have hS' := hs i w
    have hp : 0 < fieldBracket (M i w) := zero_lt_one.trans_le hR
    have hq : 0 < S i w := zero_lt_one.trans_le hS'
    rw [momentFactor_on_core n T (Real.log_nonneg hR) ((Real.log_le_self hp.le).trans hw.1),
      momentFactor_on_core b T (Real.log_nonneg hS') ((Real.log_le_self hq.le).trans hw.2),
      exp_half_log_sq hp,exp_half_log_sq hq, ENNReal.ofReal_pow hp.le, ENNReal.ofReal_pow hq.le]
    simp [multiplierPairDensity,multiplierDensity,mul_assoc]
  have hmeas : MeasurableSet (multiplierCore (M i) (S i) T) := by
    unfold multiplierCore fieldBracket
    change MeasurableSet ({w | Real.sqrt (1+(M i w)^2) ≤ (T:ℝ)} ∩ {w | S i w ≤ (T:ℝ)})
    exact (measurableSet_le (by fun_prop) measurable_const).inter (measurableSet_le (hS i) measurable_const)
  rw [setLIntegral_congr_fun (μ := μ i j) hmeas hcore]
  apply (setLIntegral_le_lintegral _ _).trans
  apply (hK i j hj _ _ (momentFactor_smooth T n) (momentFactor_compact T n)
    (momentFactor_smooth T b) (momentFactor_compact T b)).trans
  have hB : (∫⁻ w, ENNReal.ofReal (S i w) * factorBudget (momentFactor T n) (Real.log (fieldBracket (M i w))) *
      factorBudget (momentFactor T b) (Real.log (S i w)) ∂μ i (j+1)) ≤ (C n*C b : ℝ≥0) *
        ∫⁻ w, multiplierDensity (M i) (S i) n (b+1) w ∂μ i (j+1) := by
    rw [←lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    apply lintegral_mono
    intro w
    have ha := factorBudget_le hder n T (zero_lt_one.trans_le (bracket_ge_one (M i w)))
    have hb := factorBudget_le hder b T (zero_lt_one.trans_le (hs i w))
    apply (mul_le_mul' (mul_le_mul_right ha _) hb).trans_eq
    change _ = (C n*C b : ℝ≥0) * (ENNReal.ofReal (fieldBracket (M i w))^n * ENNReal.ofReal (S i w)^(b+1))
    simp only [C, ENNReal.ofReal, ENNReal.coe_mul, pow_succ]
    ac_rfl
  apply (mul_le_mul_right hB (K:ℝ≥0∞)).trans
  simp only [ENNReal.coe_mul,←mul_assoc]
  exact mul_le_mul_right le_add_self _

end ThermalCrystals.Ground.ColumnEngine
