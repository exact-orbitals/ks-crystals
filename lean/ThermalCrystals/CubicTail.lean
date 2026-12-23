module

public import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.TightNormed

/-!
# The size of the high level sets of a function

`HasCubicTail μ f ℓ` says that `t³ μ {|f| > t}` tends to `ℓ` as `t → ∞`. A function in `L³` has
limit zero, adding such a function does not change the limit of another, and functions that are
large on disjoint sets add their limits.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace ThermalCrystals

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

/-- The cubic distribution function of `f` tends to `ℓ` at high levels. -/
def HasCubicTail (μ : Measure α) (f : α → ℝ) (ℓ : ℝ) : Prop :=
  Tendsto (fun t : ℝ => t ^ 3 * μ.real {x | t < |f x|}) atTop (𝓝 ℓ)

namespace HasCubicTail

variable {f g r : α → ℝ} {ℓ ℓ' : ℝ}

omit [IsFiniteMeasure μ] in
theorem congr_ae (hf : HasCubicTail μ f ℓ) (h : f =ᵐ[μ] g) : HasCubicTail μ g ℓ := by
  refine Tendsto.congr (fun t => ?_) hf
  rw [measureReal_congr (h.mono fun x hx => ?_)]
  change t < |f x| ↔ t < |g x|
  rw [hx]

omit [IsFiniteMeasure μ] in
theorem comp_measurePreserving (hf : HasCubicTail μ f ℓ) (fm : AEStronglyMeasurable f μ)
    {T : α → α} (hT : MeasurePreserving T μ μ) : HasCubicTail μ (fun x => f (T x)) ℓ := by
  refine Tendsto.congr (fun t => ?_) hf
  have hm : NullMeasurableSet {x | t < |f x|} μ :=
    nullMeasurableSet_lt aemeasurable_const fm.norm.aemeasurable
  rw [measureReal_def, measureReal_def, ← hT.measure_preimage hm]
  rfl

omit [IsFiniteMeasure μ] in
theorem const_mul (hf : HasCubicTail μ f ℓ) {c : ℝ} (hc : 0 < c) :
    HasCubicTail μ (fun x => c * f x) (c ^ 3 * ℓ) := by
  refine Tendsto.congr (fun t => ?_)
    ((hf.comp (tendsto_id.atTop_div_const hc)).const_mul (c ^ 3))
  have : {x | t / c < |f x|} = {x | t < |c * f x|} := by
    ext x
    simp only [mem_ofPred_eq, abs_mul, abs_of_pos hc, div_lt_iff₀' hc]
  simp only [Function.comp_apply, id_eq, this]
  field_simp

omit [IsFiniteMeasure μ] in
/-- For a bounded function the limit is zero. -/
theorem of_bounded {C : ℝ} (h : ∀ᵐ x ∂μ, |f x| ≤ C) : HasCubicTail μ f 0 := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop C] with t ht
  have : μ.real {x | t < |f x|} = 0 := by
    rw [measureReal_def, measure_mono_null (t := {x | ¬ |f x| ≤ C}) (fun x hx => ?_) h,
      ENNReal.toReal_zero]
    exact not_le.mpr (ht.trans_lt hx)
  rw [this, mul_zero]

/-- For a function in `L³` the limit is zero. -/
theorem of_memLp (hf : MemLp f 3 μ) : HasCubicTail μ f 0 := by
  have fin : ∫⁻ x, ‖f x‖ₑ ^ 3 ∂μ ≠ ∞ := by
    simpa using (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by norm_num) (by norm_num)
      hf.eLpNorm_lt_top).ne
  have small : Tendsto (fun t : ℝ => μ {x | t < |f x|}) atTop (𝓝 0) := by
    have h := tendsto_measure_norm_gt_of_isTightMeasureSet
      (isTightMeasureSet_singleton (μ := μ.map f))
    simp only [mem_singleton_iff, iSup_iSup_eq_left] at h
    refine h.congr fun t => ?_
    rw [Measure.map_apply_of_aemeasurable hf.aestronglyMeasurable.aemeasurable
      (measurableSet_lt measurable_const measurable_norm)]
    rfl
  have lim := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_setLIntegral_zero fin small)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with t ht
    positivity
  · filter_upwards [eventually_ge_atTop 0] with t ht
    have bound : ENNReal.ofReal t ^ 3 * μ {x | t < |f x|} ≤ ∫⁻ x in {x | t < |f x|}, ‖f x‖ₑ ^ 3 ∂μ := by
      rw [← setLIntegral_const]
      refine setLIntegral_mono_ae (hf.aestronglyMeasurable.eNorm.pow_const 3).restrict
        (.of_forall fun x hx => ?_)
      rw [Real.eNorm_eq_ofReal_abs]
      gcongr
      exact (le_of_lt hx : t ≤ |f x|)
    have h := ENNReal.toReal_mono (ne_top_of_le_ne_top fin (setLIntegral_le_lintegral _ _)) bound
    rwa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal ht] at h

/-- Adding a function with limit zero does not change the limit. -/
theorem add_zero_tail (hf : HasCubicTail μ f ℓ) (hr : HasCubicTail μ r 0) :
    HasCubicTail μ (fun x => f x + r x) ℓ := by
  have scale {h : α → ℝ} {a c : ℝ} (hh : HasCubicTail μ h a) (hc : 0 < c) :
      Tendsto (fun t : ℝ => t ^ 3 * μ.real {x | c * t < |h x|}) atTop (𝓝 ((c ^ 3)⁻¹ * a)) := by
    refine Tendsto.congr (fun t => ?_)
      ((hh.comp (tendsto_id.const_mul_atTop hc)).const_mul (c ^ 3)⁻¹)
    simp only [Function.comp_apply, id_eq]
    field_simp
  have upper (ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) 1) (t : ℝ) (ht : 0 < t) :
      t ^ 3 * μ.real {x | t < |f x + r x|} ≤
        t ^ 3 * μ.real {x | (1 - ε) * t < |f x|} + t ^ 3 * μ.real {x | ε * t < |r x|} := by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ((measureReal_mono fun x hx => ?_).trans
      (measureReal_union_le _ _)) (by positivity)
    by_contra hn
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hn hx
    linarith [abs_add_le (f x) (r x), hn.1, hn.2]
  have lower (ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) 1) (t : ℝ) (ht : 0 < t) :
      t ^ 3 * μ.real {x | (1 + ε) * t < |f x|} - t ^ 3 * μ.real {x | ε * t < |r x|} ≤
        t ^ 3 * μ.real {x | t < |f x + r x|} := by
    rw [sub_le_iff_le_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left ((measureReal_mono fun x hx => ?_).trans
      (measureReal_union_le _ _)) (by positivity)
    by_contra hn
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hn hx
    have := abs_sub (f x + r x) (r x)
    rw [add_sub_cancel_right] at this
    linarith [hn.1, hn.2]
  have near {φ : ℝ → ℝ} (hφ : ContinuousAt φ 0) {U : Set ℝ} (hU : U ∈ 𝓝 (φ 0)) :
      ∃ ε ∈ Ioo (0 : ℝ) 1, φ ε ∈ U := by
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), φ ε ∈ U := (hφ.eventually hU).filter_mono nhdsWithin_le_nhds
    obtain ⟨ε, h2, h3⟩ := (h1.and (Ioo_mem_nhdsGT one_pos)).exists
    exact ⟨ε, h3, h2⟩
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨ε, hε, hlt⟩ := near (φ := fun ε => ((1 + ε) ^ 3)⁻¹ * ℓ) (by fun_prop (disch := norm_num))
      (U := Ioi a) (Ioi_mem_nhds (by simpa using ha))
    have lim := (scale hf (by linarith [hε.1] : 0 < 1 + ε)).sub (scale hr hε.1)
    rw [mul_zero, sub_zero] at lim
    filter_upwards [lim.eventually (Ioi_mem_nhds hlt), eventually_gt_atTop 0] with t h1 h2
    exact lt_of_lt_of_le h1 (lower ε hε t h2)
  · obtain ⟨ε, hε, hlt⟩ := near (φ := fun ε => ((1 - ε) ^ 3)⁻¹ * ℓ) (by fun_prop (disch := norm_num))
      (U := Iio a) (Iio_mem_nhds (by simpa using ha))
    have lim := (scale hf (by linarith [hε.2] : 0 < 1 - ε)).add (scale hr hε.1)
    rw [mul_zero, add_zero] at lim
    filter_upwards [lim.eventually (Iio_mem_nhds hlt), eventually_gt_atTop 0] with t h1 h2
    exact lt_of_le_of_lt (upper ε hε t h2) h1

/-- Two functions that are never large at the same point add their limits. -/
theorem add_of_separated (hf : HasCubicTail μ f ℓ) (hg : HasCubicTail μ g ℓ')
    (gm : AEStronglyMeasurable g μ) {C : ℝ}
    (h : ∀ x, |f x| ≤ C ∨ |g x| ≤ C) : HasCubicTail μ (fun x => f x + g x) (ℓ + ℓ') := by
  have max_tail : HasCubicTail μ (fun x => max |f x| |g x|) (ℓ + ℓ') := by
    refine Tendsto.congr' ?_ (hf.add hg)
    filter_upwards [eventually_ge_atTop C] with t ht
    have split : {x | t < |(max |f x| |g x|)|} = {x | t < |f x|} ∪ {x | t < |g x|} := by
      ext x
      simp only [mem_ofPred_eq, mem_union, abs_of_nonneg (le_max_of_le_left (abs_nonneg (f x))),
        lt_max_iff]
    have disj : Disjoint {x | t < |f x|} {x | t < |g x|} := by
      refine disjoint_left.2 fun x h1 h2 => ?_
      rcases h x with h3 | h3
      · exact absurd (ht.trans_lt h1) (not_lt.2 h3)
      · exact absurd (ht.trans_lt h2) (not_lt.2 h3)
    have meas : NullMeasurableSet {x | t < |g x|} μ :=
      nullMeasurableSet_lt aemeasurable_const gm.norm.aemeasurable
    rw [split, measureReal_union₀ meas disj.aedisjoint, mul_add]
  have abs_tail := max_tail.add_zero_tail
    (r := fun x => |f x + g x| - max |f x| |g x|) (of_bounded (C := C) (.of_forall fun x => ?_))
  · simpa only [HasCubicTail, add_sub_cancel, abs_abs] using abs_tail
  · have h1 := abs_add_le (f x) (g x)
    have h2 := abs_sub_abs_le_abs_sub (f x) (-g x)
    have h3 := abs_sub_abs_le_abs_sub (g x) (-f x)
    rw [abs_neg, sub_neg_eq_add] at h2 h3
    rw [add_comm (g x)] at h3
    rw [abs_le]
    rcases le_total |f x| |g x| with h4 | h4
    · rw [max_eq_right h4]
      rcases h x with h5 | h5 <;> constructor <;> linarith
    · rw [max_eq_left h4]
      rcases h x with h5 | h5 <;> constructor <;> linarith

/-- Finitely many functions, each bounded off its own set, with disjoint sets, add their
limits. -/
theorem sum_of_disjoint {ι : Type*} (s : Finset ι) {f : ι → α → ℝ} {ℓ : ι → ℝ} {U : ι → Set α}
    {C : ℝ} (hf : ∀ i, HasCubicTail μ (f i) (ℓ i)) (fm : ∀ i, AEStronglyMeasurable (f i) μ)
    (disj : Pairwise fun i j => Disjoint (U i) (U j)) (off : ∀ i, ∀ x ∉ U i, |f i x| ≤ C) :
    HasCubicTail μ (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, ℓ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using of_bounded (μ := μ) (f := fun _ => 0) (C := 0) (by simp)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    refine (hf a).add_of_separated ih
      (Finset.aestronglyMeasurable_fun_sum _ fun i _ => fm i)
      (C := max C (s.card * C)) fun x => ?_
    by_cases hx : x ∈ U a
    · right
      calc |∑ i ∈ s, f i x| ≤ ∑ i ∈ s, |f i x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ s, C := Finset.sum_le_sum fun i hi =>
          off i x (disjoint_left.1 (disj (ne_of_mem_of_not_mem hi ha).symm) hx)
        _ = s.card * C := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := le_max_right _ _
    · exact .inl ((off a x hx).trans (le_max_left _ _))

end HasCubicTail
end ThermalCrystals
