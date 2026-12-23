module

public import ThermalCrystals.Ground.MultiplierGradients

/-! # Signed field tests on the measure of a masked Hilbert column -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal InnerProductSpace
namespace ThermalCrystals.Ground.ColumnRegularity

/-- The positive density obtained by pairing the two field tests with the signed field. -/
private def observedDensity (t : FieldTest) (m s : ℝ) : ℝ :=
  m^2/fieldBracket m * t.p (Real.log (fieldBracket m))^2 * t.q (Real.log s)^2

private theorem bracket_pos (m : ℝ) : 0 < fieldBracket m := Real.sqrt_pos_of_pos (by positivity)

private theorem observed_nonneg (t : FieldTest) (m s : ℝ) : 0 ≤ observedDensity t m s :=
  mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) (bracket_pos m).le) (sq_nonneg _)) (sq_nonneg _)

private theorem observed_bound (t : FieldTest) : ∃ B : ℝ, ∀ m s, observedDensity t m s ≤ B := by
  obtain ⟨r,hr⟩ := t.p_compact.isBounded.subset_closedBall 0
  obtain ⟨P,hP⟩ := t.p_compact.exists_bound_of_continuous t.p_smooth.continuous
  obtain ⟨S,hS⟩ := t.q_compact.exists_bound_of_continuous t.q_smooth.continuous
  refine ⟨Real.exp r*P^2*S^2,?_⟩
  intro m s
  by_cases h : t.p (Real.log (fieldBracket m)) = 0
  · simp only [observedDensity,h,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_mul]
    positivity
  · have h₁ := hr (subset_tsupport t.p h)
    have hlog : Real.log (fieldBracket m) ≤ r := (le_abs_self _).trans (mem_closedBall_zero_iff.mp h₁)
    have bnd : fieldBracket m ≤ Real.exp r := by simpa [Real.exp_log (bracket_pos m)] using Real.exp_le_exp.mpr hlog
    have mcap : m^2/fieldBracket m ≤ fieldBracket m := by
      rw [div_le_iff₀ (bracket_pos m),←sq]
      dsimp [fieldBracket]; rw [Real.sq_sqrt (by positivity)]; linarith
    apply mul_le_mul _ _ (sq_nonneg _) (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    · apply mul_le_mul (mcap.trans bnd) _ (sq_nonneg _) (Real.exp_pos _).le
      simpa only [Real.norm_eq_abs,sq_abs] using pow_le_pow_left₀ (norm_nonneg _) (hP (Real.log (fieldBracket m))) 2
    · simpa only [Real.norm_eq_abs,sq_abs] using pow_le_pow_left₀ (norm_nonneg _) (hS (Real.log s)) 2

private theorem observed_measurable {Ω : Type*} [MeasurableSpace Ω] (t : FieldTest) {M S : Ω → ℝ}
    (hM : Measurable M) (hS : Measurable S) : Measurable (fun x => observedDensity t (M x) (S x)) := by
  have hp := t.p_smooth.continuous.measurable
  have hq := t.q_smooth.continuous.measurable
  unfold observedDensity fieldBracket
  fun_prop

/-- At finite test cutoff the signed pairing is absolutely integrable from the ordinary
L² mass alone. Its real value is exactly the positive density on the column. -/
theorem FieldTest.masked_field_pair {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (t : FieldTest) (μ : Measure Ω)
    (mask : Ω → ℝ) (F : Ω → H) (hm : MemLp (fun x => mask x • F x) 2 μ)
    (M S : Ω → ℝ) (hM : Measurable M) (hS : Measurable S) :
    let ψ := fun (signed : Bool) (x : Ω) => t.value signed (M x) (S x) • (mask x • F x)
    Integrable (fun x => (inner ℂ (ψ false x) (M x • ψ true x)).re) μ ∧
      t.pair M S (maskedColumnMeasure μ mask F) =
        ENNReal.ofReal (∫ x, (inner ℂ (ψ false x) (M x • ψ true x)).re ∂μ) := by
  let f := fun x => mask x • F x
  let a := fun x => observedDensity t (M x) (S x)
  let s := fun (b : Bool) x => t.value b (M x) (S x) • f x
  have pos (x) := observed_nonneg t (M x) (S x)
  have den (x : Ω) : ‖f x‖^2 = (mask x)^2*‖F x‖^2 := by simp [f,norm_smul,mul_pow]
  have e (x : Ω) : (inner ℂ (s false x) (M x • s true x)).re = a x*‖f x‖^2 := by
    simp only [s,←Complex.coe_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,inner_self_eq_norm_sq_to_K]
    change ((M x:ℂ)*((t.value true (M x) (S x):ℂ)*((t.value false (M x) (S x):ℂ)*(‖f x‖:ℂ)^2))).re = _
    simp only [←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.ofReal_re,FieldTest.value,Bool.false_eq_true,
      ↓reduceIte,one_mul,a,observedDensity]
    ring
  have hi : Integrable (fun x => ‖f x‖^2) μ := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  obtain ⟨B,bound⟩ := observed_bound t
  have i : Integrable (fun x => a x*‖f x‖^2) μ := (hi.const_mul B).mono'
    ((observed_measurable t hM hS).aestronglyMeasurable.mul hi.aestronglyMeasurable) (.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pos _) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (bound _ _) (sq_nonneg _))
  change Integrable (fun x => (inner ℂ (s false x) (M x • s true x)).re) μ ∧ _ = ENNReal.ofReal (∫ x, (inner ℂ (s false x) (M x • s true x)).re ∂μ)
  simp_rw [e]
  refine ⟨i,?_⟩
  have hm' : AEMeasurable (fun x => ENNReal.ofReal ((mask x)^2*‖F x‖^2)) μ := by
    simp_rw [←den]
    exact hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have real (x : Ω) : ENNReal.ofReal ((M x)^2/fieldBracket (M x)) *
      ENNReal.ofReal ((t.p (Real.log (fieldBracket (M x))))^2) * ENNReal.ofReal ((t.q (Real.log (S x)))^2) =
      ENNReal.ofReal (a x) := by
    dsimp [a,observedDensity]
    rw [ENNReal.ofReal_mul (mul_nonneg (div_nonneg (sq_nonneg _) (bracket_pos _).le) (sq_nonneg _)),
      ENNReal.ofReal_mul (div_nonneg (sq_nonneg _) (bracket_pos _).le)]
  unfold FieldTest.pair maskedColumnMeasure
  simp_rw [real]
  rw [lintegral_withDensity_eq_lintegral_mul₀ hm' (observed_measurable t hM hS).ennreal_ofReal.aemeasurable,
    ofReal_integral_eq_lintegral_ofReal i (.of_forall fun x => mul_nonneg (pos x) (sq_nonneg _))]
  apply lintegral_congr
  intro x
  change ENNReal.ofReal ((mask x)^2*‖F x‖^2)*ENNReal.ofReal (a x) = ENNReal.ofReal (a x*‖f x‖^2)
  rw [←den,ENNReal.ofReal_mul (show 0 ≤ a x from pos x),mul_comm]

end ThermalCrystals.Ground.ColumnRegularity
