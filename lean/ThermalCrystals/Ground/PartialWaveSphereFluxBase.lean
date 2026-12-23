module

public import ThermalCrystals.Ground.PartialWaveLift
public import ThermalCrystals.Ground.RadialHardy
public import ThermalCrystals.Ground.MixedSobolevPointValue

/-! # Radial scalar tests in the lifted Euclidean space -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground

theorem contDiff_flux_radial_test (d : ℕ) {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η)
    (hs : tsupport η ⊆ Ioi 0) :
    ContDiff ℝ ∞ fun x : MixedSobolev.PartialWaveSpace d => η ‖x‖ := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x = 0
  · subst x
    have h0 : (0 : ℝ) ∉ tsupport η := fun h => (lt_irrefl (0 : ℝ)) (hs h)
    have he := continuous_norm.continuousAt.preimage_mem_nhds
      ((isClosed_tsupport η).isOpen_compl.mem_nhds (show ‖(0 : MixedSobolev.PartialWaveSpace d)‖ ∈ _ by simpa using h0))
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [he] with x hx
    exact image_eq_zero_of_notMem_tsupport hx
  · exact hη.contDiffAt.comp x (contDiffAt_norm ℝ hx)

/-- The derivative of a radial test on a positive-radius ray. -/
theorem fderiv_flux_radial_test (d : ℕ) {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η)
    (v : MixedSobolev.PartialWaveSpace d) {r : ℝ} (hr : 0 < r) (u : sphere (0 : MixedSobolev.PartialWaveSpace d) 1) :
    fderiv ℝ (fun x : MixedSobolev.PartialWaveSpace d => η ‖x‖) (r • (u : MixedSobolev.PartialWaveSpace d)) v =
      deriv η r * inner ℝ v (u : MixedSobolev.PartialWaveSpace d) := by
  let x := r • (u : MixedSobolev.PartialWaveSpace d)
  have hn : ‖x‖ = r := by simp [x, norm_smul, abs_of_pos hr]
  have hn' : 0 < ‖x‖ := hn.symm ▸ hr
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (by positivity)
  have hfun : (fun y : MixedSobolev.PartialWaveSpace d => √(‖y‖ ^ 2)) = fun y => ‖y‖ :=
    funext fun y => Real.sqrt_sq (norm_nonneg y)
  rw [hfun] at h
  have hh := ((hη.differentiable (by simp) ‖x‖).hasDerivAt.comp_hasFDerivAt x h).fderiv
  change fderiv ℝ (η ∘ (fun z : MixedSobolev.PartialWaveSpace d => ‖z‖)) x v = _
  rw [hh]
  simp only [smul_apply, smul_eq_mul, add_apply, innerSL_apply_apply,
    hn, Real.sqrt_sq hr.le, two_nsmul]
  rw [show x = r • (u : MixedSobolev.PartialWaveSpace d) from rfl, real_inner_smul_left, real_inner_comm (u : MixedSobolev.PartialWaveSpace d) v]
  field_simp
  ring

/-- Scalar integration by parts, with the second smooth function compactly supported. -/
theorem flux_test_IBP {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] {f g : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (v : E) :
    (∫ x, f x * fderiv ℝ g x v) = -∫ x, fderiv ℝ f x v * g x := by
  have df := (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (hf.continuous_fderiv (by simp))
  have dg := (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (hg.continuous_fderiv (by simp))
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact (df.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left
  · exact (hf.continuous.mul dg).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v).mul_left
  · exact (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left
  · exact fun x _ => hf.differentiable (by simp) x
  · exact fun x _ => hg.differentiable (by simp) x

end ThermalCrystals.Ground
