import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

/-! A global small-power moment comparison on the probability cell. Pointwise
bounds on the logarithm establish differentiability at zero and disappear from
the quantitative conclusion. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
noncomputable section
namespace ThermalCrystals.QuotientThermal

private theorem dyadic_slope {F : ℝ → ℝ} {b : ℝ} (hb : 0 < b) (h0 : F 0 = 0)
    (hD : HasDerivAt F 0 0) (hstep : ∀ s, 0 < s → s ≤ b → F s ≤ 2 * F (s/2)) :
    F b ≤ 0 := by
  let d := fun n : ℕ => b * (1/2:ℝ)^n
  have hd (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  have hdb (n : ℕ) : d n ≤ b := by
    exact mul_le_of_le_one_right hb.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hsucc (n : ℕ) : d (n+1) = d n/2 := by dsimp [d]; rw [pow_succ]; ring
  have hle (n : ℕ) : F b/b ≤ F (d n)/(d n) := by
    induction n with
    | zero => simp [d]
    | succ n ih =>
      rw [hsucc]
      apply ih.trans
      calc
        _ ≤ (2*F (d n/2))/(d n) := div_le_div_of_nonneg_right (hstep _ (hd n) (hdb n)) (hd n).le
        _ = _ := by ring
  have ht : Tendsto d atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)).const_mul b
  have ht' : Tendsto d atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨ht,Eventually.of_forall fun n => (hd n).ne'⟩
  have hlim : Tendsto (fun n => F (d n)/d n) atTop (𝓝 0) := by
    simpa only [Function.comp_def,slope_def_field,h0,sub_zero] using hD.tendsto_slope.comp ht'
  simpa using (div_le_iff₀ hb).mp (ge_of_tendsto hlim (Eventually.of_forall hle))

private theorem neg_log_one_sub {x : ℝ} (hx : 0 ≤ x) (hsmall : x ≤ 1/2) :
    -Real.log (1-x) ≤ 2*x := by
  have hd : 0 < 1-x := by linarith
  calc
    _ = Real.log (1/(1-x)) := by simp
    _ ≤ 1/(1-x)-1 := Real.log_le_sub_one_of_pos (by positivity)
    _ ≤ _ := by
      apply sub_le_iff_le_add.mpr
      apply (div_le_iff₀ hd).mpr
      nlinarith only [mul_nonneg hx (show 0 ≤ 1-2*x by linarith)]

/-- The two raw moments are of the same positive bounded function. The signed
Poincaré recurrence supplies a uniform product bound independent of its (possibly
nonuniform) lower and upper pointwise cutoffs. -/
theorem small_power_moment_product {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {z : Ω → ℝ} (hz : AEStronglyMeasurable z μ)
    {l u A b : ℝ} (hl : 0 < l) (hlu : ∀ᵐ x ∂μ, l ≤ z x ∧ z x ≤ u)
    (hA : 0 ≤ A) (hb : 0 < b) (hAb : A*b^2 ≤ 1/2)
    (hrec : ∀ s : ℝ, |s| ≤ b → (1-A*s^2)*(∫ x, z x^s ∂μ) ≤
      (∫ x, z x^(s/2) ∂μ)^2) :
    (∫ x, z x^b ∂μ) * (∫ x, z x^(-b) ∂μ) ≤ Real.exp (8*A*b^2) := by
  let X := fun x => Real.log (z x)
  let Z := mgf X μ
  let H := cgf X μ
  have hm : AEStronglyMeasurable X μ := hz.aemeasurable.log.aestronglyMeasurable
  have hxB : ∀ᵐ x ∂μ, |X x| ≤ max |Real.log l| |Real.log u| := by
    filter_upwards [hlu] with x h
    apply abs_le_max_abs_abs
    · exact Real.log_le_log hl h.1
    · exact Real.log_le_log (hl.trans_le h.1) h.2
  have hi (t : ℝ) : Integrable (fun x => Real.exp (t * X x)) μ := by
    apply (integrable_const (Real.exp (|t| * (max |Real.log l| |Real.log u|)))).mono'
      (Real.continuous_exp.comp_aestronglyMeasurable (hm.const_mul t))
    filter_upwards [hxB] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ |t * X x| := le_abs_self _
      _ = _ := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  have hZ (t : ℝ) : Z t = ∫ x, z x^t ∂μ := by
    apply integral_congr_ae
    filter_upwards [hlu] with x hx
    simp only [X,Real.rpow_def_of_pos (hl.trans_le hx.1),mul_comm]
  have hzpos (t : ℝ) : 0 < Z t := mgf_pos (hi t)
  have hset : integrableExpSet X μ = univ := eq_univ_of_forall hi
  have han : DifferentiableAt ℝ H 0 := (analyticAt_cgf (by simp [hset] :
    (0:ℝ) ∈ interior (integrableExpSet X μ))).differentiableAt
  have hH (t : ℝ) : H t = Real.log (Z t) := rfl
  have hstep (s : ℝ) (hs : |s| ≤ b) : H s ≤ 2*H (s/2)+2*A*s^2 := by
    have hX : A*s^2 ≤ 1/2 := by
      apply le_trans _ hAb
      apply mul_le_mul_of_nonneg_left _ hA
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg s) hs 2
    have hden : 0 < 1-A*s^2 := by linarith
    have hpos := mul_pos hden (hzpos s)
    have h := hrec s hs
    simp only [← hZ] at h
    have hlog := Real.log_le_log hpos h
    rw [Real.log_mul hden.ne' (hzpos s).ne', Real.log_pow] at hlog
    simp only [hH]
    nlinarith only [hlog,neg_log_one_sub (mul_nonneg hA (sq_nonneg s)) hX]
  let F := fun t => H t+H (-t)-8*A*t^2
  have h0 : F 0 = 0 := by simp [F,H,cgf]
  have hD : HasDerivAt F 0 0 := by
    have d := han.hasDerivAt
    have d' : HasDerivAt H (deriv H 0) (-(0:ℝ)) := by simpa using d
    have hn := d'.comp 0 ((hasDerivAt_id (0:ℝ)).neg)
    have hpow := (((hasDerivAt_id (0:ℝ)).pow 2).const_mul (8*A))
    convert (d.add hn).sub hpow using 1 <;> first | rfl | simp
  have hFb := dyadic_slope hb h0 hD (by
    intro s hs hsb
    have hr := hstep s (by simpa only [abs_of_pos hs] using hsb)
    have hr' := hstep (-s) (by simpa only [abs_neg,abs_of_pos hs] using hsb)
    simp only [neg_div,neg_sq] at hr'
    dsimp only [F]
    linarith only [hr,hr'])
  have htotal : H b + H (-b) ≤ 8*A*b^2 := by dsimp only [F] at hFb; linarith only [hFb]
  rw [←hZ,←hZ,← Real.exp_log (hzpos b),← Real.exp_log (hzpos (-b)),← Real.exp_add]
  exact Real.exp_le_exp.mpr htotal

end ThermalCrystals.QuotientThermal
