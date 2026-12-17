import ThermalCrystals.Ground.GenericProductChartCoreAtoms
import ThermalCrystals.Ground.HilbertHardyMollification
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! # Strong approximation by compact normalized chart mollifiers in every dimension

The compact-support approximation follows the L² argument for the three-dimensional
one-electron form and uses the dimension-independent Hilbert mollifier contraction. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Convolution Pointwise ENNReal Topology
namespace ThermalCrystals.Ground.ColumnEngine
variable {dim : ℕ}

/-- A normalized compact chart mollifier contracts L² in any Hilbert fibre. -/
theorem productChart_mollify_memLp_and_energy {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : ContDiffBump (0 : ProductChartSpace dim)) {f : ProductChartSpace dim → H} (hf : MemLp f 2 volume) :
    MemLp (b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f) 2 volume ∧
    (∫ x, ‖(b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f) x‖^2) ≤ ∫ x, ‖f x‖^2 :=
  hilbert_mollifier_norm_sq_le b.hasCompactSupport_normed b.continuous_normed b.nonneg_normed b.integral_normed hf

/-- Vanishing squared L² integrals imply vanishing L² seminorms. -/
private theorem tendsto_eLpNorm_two_of_energy {E : Type*} [NormedAddCommGroup E]
    {f : ℕ → (ProductChartSpace dim) → E} (hf : ∀ n, MemLp (f n) 2 volume)
    (hlim : Tendsto (fun n => ∫ x, ‖f n x‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) 2 volume) atTop (𝓝 0) := by
  have he : ∀ n, eLpNorm (f n) 2 volume = ENNReal.ofReal (Real.sqrt (∫ x, ‖f n x‖ ^ 2)) := by
    intro n
    rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) (hf n)]
    norm_num [Real.sqrt_eq_rpow]
  simp_rw [he]
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim.sqrt
  simpa [Function.comp_def] using h

/-- A normalized bump average obeys the same uniform bound as its argument. -/
private theorem mollify_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (b : ContDiffBump (0 : (ProductChartSpace dim))) {g : (ProductChartSpace dim) → E} {C : ℝ}
    (hg : AEStronglyMeasurable g volume) (hC : ∀ x, ‖g x‖ ≤ C) (x : (ProductChartSpace dim)) :
    ‖(b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x‖ ≤ C := by
  have hgl : LocallyIntegrable g volume :=
    (memLp_top_of_bound hg C (Eventually.of_forall hC)).locallyIntegrable le_top
  have hi : Integrable (fun y => b.normed volume y • g (x - y)) volume :=
    ((b.hasCompactSupport_normed (μ := volume)).convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ) b.continuous_normed hgl) x
  change ‖∫ y, b.normed volume y • g (x - y)‖ ≤ C
  calc
    _ ≤ ∫ y, ‖b.normed volume y • g (x - y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, b.normed volume y * C := by
      refine integral_mono_ae hi.norm (b.integrable_normed.mul_const C) ?_
      exact Eventually.of_forall fun y => by
        change ‖b.normed volume y • g (x - y)‖ ≤ b.normed volume y * C
        rw [norm_smul, Real.norm_of_nonneg (b.nonneg_normed y)]
        exact mul_le_mul_of_nonneg_left (hC _) (b.nonneg_normed y)
    _ = C := by rw [integral_mul_const, b.integral_normed, one_mul]

/-- Smooth bump averages tend to a continuous compactly supported function in L². -/
private theorem mollify_cc_tendsto {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (b : ℕ → ContDiffBump (0 : (ProductChartSpace dim)))
    (hb : ∀ n, (b n).rOut ≤ 1) (hbr : Tendsto (fun n => (b n).rOut) atTop (𝓝 0))
    {g : (ProductChartSpace dim) → E} (hg : Continuous g) (hgc : HasCompactSupport g) :
    Tendsto (fun n => eLpNorm ((b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g - g)
      2 volume) atTop (𝓝 0) := by
  let K : Set (ProductChartSpace dim) := Metric.closedBall (0 : (ProductChartSpace dim)) 1 + tsupport g
  have hK : IsCompact K := (isCompact_closedBall (0 : (ProductChartSpace dim)) 1).add hgc
  obtain ⟨C, hC⟩ := (hgc.isCompact_range hg).isBounded.exists_norm_le
  have hCg : ∀ x, ‖g x‖ ≤ C := fun x => hC _ ⟨x, rfl⟩
  have hC0 : 0 ≤ C := (norm_nonneg (g 0)).trans (hCg 0)
  have hsG : Function.support g ⊆ K := by
    intro x hx
    exact ⟨0, by simp, x, subset_closure hx, by simp⟩
  have hs : ∀ n, Function.support
      ((b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) ⊆ K := by
    intro n x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := MeasureTheory.support_convolution_subset
      (ContinuousLinearMap.lsmul ℝ ℝ) hx
    refine ⟨y, ?_, z, subset_closure hz, rfl⟩
    have hyb : y ∈ Metric.ball (0 : (ProductChartSpace dim)) (b n).rOut := by
      rwa [(b n).support_normed_eq] at hy
    exact Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hyb).le.trans (hb n))
  have hgm : MemLp g 2 volume := hg.memLp_of_hasCompactSupport hgc
  have hm : ∀ n, MemLp
      ((b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g - g) 2 volume :=
    fun n => (productChart_mollify_memLp_and_energy (b n) hgm).1.sub hgm
  apply tendsto_eLpNorm_two_of_energy hm
  have hboundI : Integrable (K.indicator (fun _ : (ProductChartSpace dim) => (2 * C) ^ 2)) volume := by
    rw [integrable_indicator_iff hK.measurableSet]
    exact integrableOn_const hK.measure_lt_top.ne
  have ht := tendsto_integral_of_dominated_convergence
    (K.indicator (fun _ : (ProductChartSpace dim) => (2 * C) ^ 2))
    (fun n => (continuous_norm.pow 2).comp_aestronglyMeasurable (hm n).aestronglyMeasurable)
    hboundI (fun n => ?_) (f := fun _ => (0 : ℝ)) ?_
  · simpa using ht
  · exact Eventually.of_forall fun x => by
      simp only [Pi.pow_apply]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
        have hn := norm_sub_le
          (((b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x) (g x)
        have hc := mollify_norm_le (b n) hg.aestronglyMeasurable hCg x
        have hgx := hCg x
        change ‖((b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x - g x‖ ^ 2 ≤ _
        nlinarith [norm_nonneg (((b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x - g x)]
      · rw [indicator_of_notMem hx]
        have hgx : g x = 0 := Function.notMem_support.mp (fun h => hx (hsG h))
        have hnx : ((b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x = 0 :=
          Function.notMem_support.mp (fun h => hx (hs n h))
        simp [Pi.sub_apply, hgx, hnx]
  · exact Eventually.of_forall fun x => by
      have h := (ContDiffBump.convolution_tendsto_right_of_continuous
        (μ := volume) hbr hg x).sub_const (g x)
      have hp := h.norm.pow 2
      simpa using hp

/-- The L² seminorm is the square root of the squared-norm integral. -/
private theorem eLpNorm_two_eq_sqrt {E : Type*} [NormedAddCommGroup E] {f : (ProductChartSpace dim) → E}
    (hf : MemLp f 2 volume) :
    eLpNorm f 2 volume = ENNReal.ofReal (Real.sqrt (∫ x, ‖f x‖ ^ 2)) := by
  rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) hf]
  norm_num [Real.sqrt_eq_rpow]

/-- Smooth bump averaging is an L² seminorm contraction. -/
private theorem mollify_eLpNorm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (b : ContDiffBump (0 : (ProductChartSpace dim))) {f : (ProductChartSpace dim) → E} (hf : MemLp f 2 volume) :
    eLpNorm (b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) 2 volume ≤ eLpNorm f 2 volume := by
  obtain ⟨hc, he⟩ := productChart_mollify_memLp_and_energy b hf
  rw [eLpNorm_two_eq_sqrt hc, eLpNorm_two_eq_sqrt hf]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt he)

/-- Normalized smooth bump averages converge strongly in L² for every L² function. -/
theorem productChart_mollify_L2_tendsto {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (b : ℕ → ContDiffBump (0 : (ProductChartSpace dim)))
    (hb : ∀ n, (b n).rOut ≤ 1) (hbr : Tendsto (fun n => (b n).rOut) atTop (𝓝 0))
    {f : (ProductChartSpace dim) → E} (hf : MemLp f 2 volume) :
    Tendsto (fun n => eLpNorm ((b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f - f)
      2 volume) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨r, hr0, hrpos, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have hr : 0 < r := ENNReal.ofReal_pos.mp hrpos
  have hδ : ENNReal.ofReal (r / 3) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  obtain ⟨g, hgc, hfg, hg, hgm⟩ := hf.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) hδ
  have hcc := (ENNReal.tendsto_nhds_zero.mp (mollify_cc_tendsto b hb hbr hg hgc))
    (ENNReal.ofReal (r / 3)) (ENNReal.ofReal_pos.mpr (by positivity))
  filter_upwards [hcc] with n hn
  have hExf := ((b n).hasCompactSupport_normed (μ := volume)).convolutionExists_left
    (ContinuousLinearMap.lsmul ℝ ℝ) ((b n).continuous_normed (μ := volume)) (hf.locallyIntegrable (by norm_num))
  have hExg := ((b n).hasCompactSupport_normed (μ := volume)).convolutionExists_left
    (ContinuousLinearMap.lsmul ℝ ℝ) ((b n).continuous_normed (μ := volume)) (hg.locallyIntegrable (μ := volume))
  have hdiff : (b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (f - g) =
      ((b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) -
      ((b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) := by
    funext x
    change (∫ y, (b n).normed volume y • (f - g) (x - y)) =
      (∫ y, (b n).normed volume y • f (x - y)) - (∫ y, (b n).normed volume y • g (x - y))
    simp only [Pi.sub_apply, smul_sub]
    exact integral_sub (hExf x) (hExg x)
  have hdec : ((b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) - f =
      (((b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (f - g)) +
        (((b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) - g)) + (g - f) := by
    rw [hdiff]
    abel
  have hrev : eLpNorm (g - f) 2 volume = eLpNorm (f - g) 2 volume := by
    rw [show g - f = -(f - g) by abel, eLpNorm_neg]
  calc
    _ = _ := congrArg (fun u : (ProductChartSpace dim) → E => eLpNorm u 2 volume) hdec
    _ ≤ (eLpNorm ((b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (f - g)) 2 volume +
        eLpNorm (((b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) - g) 2 volume) +
        eLpNorm (g - f) 2 volume :=
      (eLpNorm_add_le
        (f := ((b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (f - g)) +
          (((b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) - g))
        (g := g - f) (p := 2) (μ := volume) (by norm_num)).trans
        (add_le_add (eLpNorm_add_le
          (f := (b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (f - g))
          (g := ((b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) - g)
          (p := 2) (μ := volume) (by norm_num)) le_rfl)
    _ ≤ (ENNReal.ofReal (r / 3) + ENNReal.ofReal (r / 3)) + ENNReal.ofReal (r / 3) := by
      exact add_le_add (add_le_add ((mollify_eLpNorm_le (b n) (hf.sub hgm)).trans hfg) hn)
        (hrev.le.trans hfg)
    _ ≤ ε := by
      rw [← ENNReal.ofReal_add (by positivity : 0 ≤ r / 3) (by positivity : 0 ≤ r / 3),
        ← ENNReal.ofReal_add (by positivity : 0 ≤ r / 3 + r / 3) (by positivity : 0 ≤ r / 3)]
      have hsum : r / 3 + r / 3 + r / 3 = r := by ring
      rw [hsum]
      exact hrε.le

end ThermalCrystals.Ground.ColumnEngine
