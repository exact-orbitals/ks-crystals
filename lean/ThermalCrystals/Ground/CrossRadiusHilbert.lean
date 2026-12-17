import Mathlib

/-!
# Integration of a derivative pairing bound in a Hilbert space

If `U : ℝ → H` is differentiable on `[r, s]` and the pairings `⟨U t, U' t⟩`, `⟨U s, U' t⟩` are
dominated by integrable functions, then `‖U r - U s‖²` and `|‖U s‖² - ‖U r‖²|` are controlled by the
integrals of the dominating functions.
-/

noncomputable section

open MeasureTheory Set intervalIntegral
open scoped InnerProductSpace

namespace ThermalCrystals.Ground

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- FTC for a scalar function whose derivative is dominated by an integrable function. -/
theorem integral_deriv_of_dominated {f f' : ℝ → ℝ} {r s : ℝ} (hrs : r ≤ s)
    (hf : ∀ t ∈ Icc r s, HasDerivAt f (f' t) t) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume r s) (hbd : ∀ t ∈ Icc r s, |f' t| ≤ g t) :
    f s - f r = ∫ t in r..s, f' t ∂volume := by
  have hmeas : AEStronglyMeasurable f' (volume.restrict (Icc r s)) := by
    have hcont : ContinuousOn f (Icc r s) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
    have hm : Measurable (deriv f) := measurable_deriv f
    refine hm.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (hf t ht).deriv
  have hint : IntervalIntegrable f' volume r s := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hrs]
    refine Integrable.mono' ((intervalIntegrable_iff_integrableOn_Ioc_of_le hrs).1 hg) ?_ ?_
    · exact hmeas.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs]; exact hbd t ⟨ht.1.le, ht.2⟩
  have hf' : ∀ t ∈ uIcc r s, HasDerivAt f (f' t) t := by rwa [uIcc_of_le hrs]
  exact (integral_eq_sub_of_hasDerivAt hf' hint).symm

/-- Differentiating `re ⟨V t, U t⟩`. -/
theorem hasDerivAt_re_inner {U U' V V' : ℝ → H} {t : ℝ} (hV : HasDerivAt V (V' t) t)
    (hU : HasDerivAt U (U' t) t) :
    HasDerivAt (fun t => (⟪V t, U t⟫_ℂ).re) ((⟪V t, U' t⟫_ℂ + ⟪V' t, U t⟫_ℂ).re) t := by
  have h1 := hV.inner ℂ hU
  have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h1
  convert h2 using 1
  · rfl
  · rfl

theorem abs_integral_le_of_abs_le {f g : ℝ → ℝ} {r s : ℝ} (hrs : r ≤ s)
    (hg : IntervalIntegrable g volume r s) (h : ∀ t ∈ Icc r s, |f t| ≤ g t) :
    |∫ t in r..s, f t| ≤ ∫ t in r..s, g t := by
  rw [← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le hrs ?_ hg
  exact Filter.Eventually.of_forall fun t ht => by
    rw [Real.norm_eq_abs]; exact h t ⟨ht.1.le, ht.2⟩

/-- **Integration of the pairing bounds.** -/
theorem norm_sub_sq_le_of_pairing {U U' : ℝ → H} {r s : ℝ} (hrs : r ≤ s)
    (hU : ∀ t ∈ Icc r s, HasDerivAt U (U' t) t) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : IntervalIntegrable g₁ volume r s) (hg₂ : IntervalIntegrable g₂ volume r s)
    (h₁ : ∀ t ∈ Icc r s, ‖⟪U t, U' t⟫_ℂ‖ ≤ g₁ t)
    (h₂ : ∀ t ∈ Icc r s, ‖⟪U s, U' t⟫_ℂ‖ ≤ g₂ t) :
    |‖U s‖ ^ 2 - ‖U r‖ ^ 2| ≤ 2 * ∫ t in r..s, g₁ t ∧
    ‖U r - U s‖ ^ 2 ≤ 2 * ∫ t in r..s, (g₁ t + g₂ t) := by
  have hsq : ∀ x : H, ‖x‖ ^ 2 = (⟪x, x⟫_ℂ).re := fun x => by
    have := inner_self_eq_norm_sq (𝕜 := ℂ) x
    simpa using this.symm
  have hg₁' : IntervalIntegrable (fun t => 2 * g₁ t) volume r s := hg₁.const_mul 2
  have hd₁ : ∀ t ∈ Icc r s, HasDerivAt (fun t => ‖U t‖ ^ 2) (2 * (⟪U t, U' t⟫_ℂ).re) t := by
    intro t ht
    have := hasDerivAt_re_inner (hU t ht) (hU t ht)
    have e : ((⟪U t, U' t⟫_ℂ + ⟪U' t, U t⟫_ℂ).re) = 2 * (⟪U t, U' t⟫_ℂ).re := by
      have := inner_re_symm (𝕜 := ℂ) (U' t) (U t)
      simp only [RCLike.re_to_complex] at this
      rw [Complex.add_re, ← this]; ring
    have h3 : (fun t => ‖U t‖ ^ 2) = fun t => (⟪U t, U t⟫_ℂ).re := funext fun t => hsq (U t)
    rw [h3, ← e]; exact this
  have hd₂ : ∀ t ∈ Icc r s, HasDerivAt (fun t => (⟪U s, U t⟫_ℂ).re) ((⟪U s, U' t⟫_ℂ).re) t := by
    intro t ht
    have := hasDerivAt_re_inner (V := fun _ => U s) (V' := fun _ => 0) (hasDerivAt_const t (U s))
      (hU t ht)
    simpa using this
  have hbd₁ : ∀ t ∈ Icc r s, |2 * (⟪U t, U' t⟫_ℂ).re| ≤ 2 * g₁ t := fun t ht => by
    rw [abs_mul, abs_two]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (h₁ t ht)) zero_le_two
  have hbd₂ : ∀ t ∈ Icc r s, |(⟪U s, U' t⟫_ℂ).re| ≤ g₂ t := fun t ht =>
    (Complex.abs_re_le_norm _).trans (h₂ t ht)
  have F1 := integral_deriv_of_dominated hrs hd₁ hg₁' hbd₁
  have F2 := integral_deriv_of_dominated hrs hd₂ hg₂ hbd₂
  have I1 := abs_integral_le_of_abs_le hrs hg₁' hbd₁
  have I2 := abs_integral_le_of_abs_le hrs hg₂ hbd₂
  have key : ‖U r - U s‖ ^ 2 = -(‖U s‖ ^ 2 - ‖U r‖ ^ 2) +
      2 * ((⟪U s, U s⟫_ℂ).re - (⟪U s, U r⟫_ℂ).re) := by
    have h1 : ‖U r - U s‖ ^ 2 = ‖U r‖ ^ 2 - 2 * (⟪U r, U s⟫_ℂ).re + ‖U s‖ ^ 2 :=
      norm_sub_sq (𝕜 := ℂ) (U r) (U s)
    have h3 := inner_re_symm (𝕜 := ℂ) (U r) (U s)
    simp only [RCLike.re_to_complex] at h3
    rw [h1, h3, ← hsq (U s)]; ring
  rw [← F1, intervalIntegral.integral_const_mul] at I1
  rw [← F2] at I2
  refine ⟨I1, ?_⟩
  rw [key, intervalIntegral.integral_add hg₁ hg₂]
  have a1 := neg_le_abs (‖U s‖ ^ 2 - ‖U r‖ ^ 2)
  have a2 := le_abs_self ((⟪U s, U s⟫_ℂ).re - (⟪U s, U r⟫_ℂ).re)
  linarith

end ThermalCrystals.Ground
