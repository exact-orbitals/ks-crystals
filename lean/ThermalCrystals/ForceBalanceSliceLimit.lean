module

public import ThermalCrystals.GibbsShortRangeCutoffGradient
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Common.Analysis.OneElectronH0

/-! # Limits of `H¹` functions in one variable for fixed other variables -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace ThermalCrystals.ForceBalance

private theorem slice_memLp {X E : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    [NormedAddCommGroup E] {f : X × Phys → E} (m : StronglyMeasurable f)
    (h : MemLp f 2 (μ.prod volume)) : ∀ᵐ x ∂μ, MemLp (fun y => f (x,y)) 2 volume := by
  filter_upwards [((memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).mp h).prod_right_ae] with x hx
  exact (memLp_two_iff_integrable_sq_norm (m.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hx

/-- If functions of `(x, y)` converge in mean square, then along a subsequence they converge in
`L²` in the variable `y` for almost every `x`. -/
theorem slice_L2_subsequence {X E : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    [NormedAddCommGroup E] (f : ℕ → X × Phys → E) (m : ∀ n, StronglyMeasurable (f n))
    (hm : ∀ n, MemLp (f n) 2 (μ.prod volume))
    (limit : Tendsto (fun n => ∫ z, ‖f n z‖^2 ∂μ.prod volume) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ x ∂μ,
      Tendsto (fun n => eLpNorm (fun y => f (k n) (x,y)) 2 volume) atTop (𝓝 0) := by
  let e n x := ∫ y, ‖f n (x,y)‖^2
  have int n := (memLp_two_iff_integrable_sq_norm (m n).aestronglyMeasurable).mp (hm n)
  have ei (n) : Integrable (e n) μ := (int n).integral_prod_left
  have pos n x : 0 ≤ e n x := integral_nonneg fun _ => sq_nonneg _
  have mass n : eLpNorm (e n) 1 μ = ENNReal.ofReal (∫ z, ‖f n z‖^2 ∂μ.prod volume) := by
    rw [← ofReal_lpNorm (memLp_one_iff_integrable.mpr (ei n)),lpNorm_one_eq_integral_norm (ei n).aestronglyMeasurable,
      integral_prod _ (int n)]
    simp only [Real.norm_of_nonneg (pos _ _),e]
  have conv : TendstoInMeasure μ e atTop (fun _ => 0) := by
    apply tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (p:=1) one_ne_zero ENNReal.one_ne_top
    change Tendsto (fun n => eLpNorm (e n-(0:X→ℝ)) 1 μ) atTop (𝓝 0)
    simp_rw [sub_zero,mass]
    simpa only [Function.comp_def,ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp limit
  obtain ⟨k,mono,conv⟩ := conv.exists_seq_tendsto_ae
  refine ⟨k,mono,?_⟩
  filter_upwards [conv,ae_all_iff.mpr (fun n => slice_memLp μ (m n) (hm n))] with x hx hmem
  have norm (n) : eLpNorm (fun y => f n (x,y)) 2 volume = ENNReal.ofReal (Real.sqrt (e n x)) := by
    rw [← ofReal_lpNorm (hmem n),lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) (hmem n).aestronglyMeasurable]
    norm_num [Real.sqrt_eq_rpow,e,one_div]
  simp_rw [norm]
  change Tendsto (fun n => e (k n) x) atTop (𝓝 (0:ℝ)) at hx
  simpa only [Function.comp_def,Real.sqrt_zero,ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp (Real.continuous_sqrt.continuousAt.tendsto.comp hx)

/-- If functions with weak gradients in `y` converge in mean square together with the gradients,
then for almost every `x` the limit is in `H¹` in the variable `y`, with the limit of the
gradients as gradient. -/
theorem closed_H1_slices {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (u : ℕ → X × Phys → ℝ) (g : ℕ → X × Phys → Phys) (v : X × Phys → ℝ) (d : X × Phys → Phys)
    (su : ∀ n, StronglyMeasurable (u n)) (sg : ∀ n, StronglyMeasurable (g n))
    (sv : StronglyMeasurable v) (sd : StronglyMeasurable d)
    (mu : ∀ n, MemLp (u n) 2 (μ.prod volume)) (mg : ∀ n, MemLp (g n) 2 (μ.prod volume))
    (mv : MemLp v 2 (μ.prod volume)) (md : MemLp d 2 (μ.prod volume))
    (weak : ∀ n, ∀ᵐ x ∂μ, RealAnalysis.H1.IsH1Gradient (fun y => u n (x,y)) (fun y => g n (x,y)))
    (ul : Tendsto (fun n => ∫ z, ‖u n z-v z‖^2 ∂μ.prod volume) atTop (𝓝 0))
    (gl : Tendsto (fun n => ∫ z, ‖g n z-d z‖^2 ∂μ.prod volume) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, RealAnalysis.H1.IsH1Gradient (fun y => v (x,y)) (fun y => d (x,y)) := by
  obtain ⟨k,km,kc⟩ := slice_L2_subsequence μ (fun n => u n-v) (fun n => (su n).sub sv)
    (fun n => (mu n).sub mv) ul
  obtain ⟨j,jm,jc⟩ := slice_L2_subsequence μ (fun n => g (k n)-d) (fun n => (sg _).sub sd)
    (fun n => (mg _).sub md) (gl.comp km.tendsto_atTop)
  filter_upwards [kc,jc,slice_memLp μ sv mv,slice_memLp μ sd md,ae_all_iff.mpr weak] with x ku jg hu hd h
  refine ⟨hu,hd,CoulombSystems.OneElectronH0.weakGradient_of_eLpNorm_tendsto
    (fun n => (h (k (j n))).1) (fun n => (h (k (j n))).2.1) hu hd (fun n => (h (k (j n))).2.2) ?_ jg⟩
  exact ku.comp jm.tendsto_atTop

end ThermalCrystals.ForceBalance
