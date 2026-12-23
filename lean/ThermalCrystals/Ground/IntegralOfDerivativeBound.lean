module

public import Mathlib

/-!
# An integral bound from a lower bound for a derivative
-/

@[expose] public noncomputable section

open MeasureTheory Set intervalIntegral

namespace ThermalCrystals.Ground

/-- If `f' ≥ κ t / m(t) · I(t) - C₀` with `I ≥ 0` monotone and `m > 0` continuous, then
`t ↦ t / m(t) · I(t)` is integrable on `[r, s]` and its integral is at most
`(f s - f r + C₀ (s - r)) / κ`. -/
theorem energy_integral_le {f m I : ℝ → ℝ} {r s κ C₀ : ℝ} (hrs : r ≤ s) (hr : 0 < r)
    (hκ : 0 < κ) (hm : ∀ t ∈ Icc r s, 0 < m t) (hmc : ContinuousOn m (Icc r s))
    (hI0 : ∀ t ∈ Icc r s, 0 ≤ I t) (hImono : MonotoneOn I (Icc r s))
    (hdiff : ∀ t ∈ Icc r s, ∃ D, HasDerivAt f D t)
    (hlow : ∀ t ∈ Icc r s, ∀ D, HasDerivAt f D t → κ * t / m t * I t - C₀ ≤ D) :
    IntervalIntegrable (fun t => t / m t * I t) volume r s ∧
      ∫ t in r..s, t / m t * I t ≤ (f s - f r + C₀ * (s - r)) / κ := by
  set g : ℝ → ℝ := fun t => f t + C₀ * t with hg
  have hD : ∀ t ∈ Icc r s, HasDerivAt g (deriv f t + C₀) t := by
    intro t ht
    obtain ⟨D, hD⟩ := hdiff t ht
    have := hD.add ((hasDerivAt_id' t).const_mul C₀)
    rw [hD.deriv]
    convert this using 1
    · simp
  have hlow' : ∀ t ∈ Icc r s, κ * (t / m t * I t) ≤ deriv f t + C₀ := by
    intro t ht
    obtain ⟨D, hD'⟩ := hdiff t ht
    have := hlow t ht D hD'
    rw [hD'.deriv]
    have e : κ * (t / m t * I t) = κ * t / m t * I t := by ring
    linarith
  have hnn : ∀ t ∈ Icc r s, 0 ≤ deriv f t + C₀ := by
    intro t ht
    have h0 : 0 ≤ t / m t * I t :=
      mul_nonneg (div_nonneg (hr.le.trans ht.1) (hm t ht).le) (hI0 t ht)
    nlinarith [hlow' t ht]
  have hgc : ContinuousOn g (Icc r s) := fun t ht => (hD t ht).continuousAt.continuousWithinAt
  have hint : IntervalIntegrable (fun t => deriv f t + C₀) volume r s := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hrs]
    have := integrableOn_deriv_of_nonneg hgc (fun t ht => hD t ⟨ht.1.le, ht.2.le⟩)
      (fun t ht => hnn t ⟨ht.1.le, ht.2.le⟩)
    exact this
  have hFTC := integral_eq_sub_of_hasDerivAt_of_le hrs hgc
    (fun t ht => hD t ⟨ht.1.le, ht.2.le⟩) hint
  -- measurability of the energy density
  set I' : ℝ → ℝ := fun t => I (max r (min t s)) with hI'
  have hI'mono : Monotone I' := fun a b hab =>
    hImono ⟨le_max_left _ _, max_le hrs (min_le_right _ _)⟩
      ⟨le_max_left _ _, max_le hrs (min_le_right _ _)⟩
      (max_le_max le_rfl (min_le_min hab le_rfl))
  have hmeasI : Measurable I' := hI'mono.measurable
  have hmeas : AEStronglyMeasurable (fun t => t / m t * I t) (volume.restrict (Icc r s)) := by
    have h1 : ContinuousOn (fun t => t / m t) (Icc r s) :=
      continuousOn_id.div hmc fun t ht => (hm t ht).ne'
    have h2 : AEStronglyMeasurable (fun t => t / m t) (volume.restrict (Icc r s)) :=
      h1.aestronglyMeasurable measurableSet_Icc
    have h3 : AEStronglyMeasurable I (volume.restrict (Icc r s)) := by
      refine hmeasI.aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      simp only [hI']
      rw [min_eq_left ht.2, max_eq_right ht.1]
    exact h2.mul h3
  have hint2 : IntervalIntegrable (fun t => t / m t * I t) volume r s := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hrs]
    have hI1 : IntegrableOn (fun t => (deriv f t + C₀) / κ) (Ioc r s) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hrs).1 hint).div_const κ
    refine Integrable.mono' hI1 (hmeas.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht' : t ∈ Icc r s := ⟨ht.1.le, ht.2⟩
    have h0 : 0 ≤ t / m t * I t :=
      mul_nonneg (div_nonneg (hr.le.trans ht'.1) (hm t ht').le) (hI0 t ht')
    rw [Real.norm_eq_abs, abs_of_nonneg h0, le_div_iff₀ hκ]
    linarith [hlow' t ht']
  refine ⟨hint2, ?_⟩
  have hle : κ * ∫ t in r..s, t / m t * I t ≤ ∫ t in r..s, (deriv f t + C₀) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hrs (hint2.const_mul κ) hint fun t ht => hlow' t ht
  rw [hFTC] at hle
  rw [le_div_iff₀ hκ]
  simp only [hg] at hle
  nlinarith [hle]

end ThermalCrystals.Ground
