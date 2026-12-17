import Common.Analysis.ProbeFree

/-! # Shared analysis lemmas: OneElectronH0

Declarations used by more than one library. Their names keep the namespace in which
they were first stated. -/

open MeasureTheory Filter Set Topology
open scoped ContDiff ENNReal InnerProductSpace Convolution Pointwise
noncomputable section
namespace CoulombSystems.OneElectronH0
open RealAnalysis.C2WeakGradient RealAnalysis.H1

/-- The one-electron configuration space is ℝ³, without a scale factor. -/
def configOne : Config 1 ≃ₗᵢ[ℝ] R3 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.uniqueProd (Fin 3) (Fin 1))

@[simp] theorem configOne_apply (x : Config 1) : configOne x = pos x 0 := by
  ext i
  rfl

@[simp] theorem configOne_symm_apply (x : R3) :
    configOne.symm x = ofPos (fun _ : Fin 1 => x) := by
  apply configOne.injective
  rw [LinearIsometryEquiv.apply_symm_apply, configOne_apply]
  rfl



/-- Jensen's squared-norm estimate for an L² function under a probability measure. -/
theorem norm_integral_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (μ : Measure R3) [IsProbabilityMeasure μ] {f : R3 → E}
    (hf : MemLp f 2 μ) : ‖∫ x, f x ∂μ‖ ^ 2 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := by
  let a : Lp ℝ 2 μ := hf.norm.toLp (fun x => ‖f x‖)
  have h1 : MemLp (fun _ : R3 => (1 : ℝ)) 2 μ := memLp_const 1
  let b : Lp ℝ 2 μ := h1.toLp (fun _ => (1 : ℝ))
  have hab : ⟪a, b⟫_ℝ = ∫ x, ‖f x‖ ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ((hf.norm.coeFn_toLp.and h1.coeFn_toLp).mono fun x hx => ?_)
    simp only [a, b] at hx ⊢
    rw [hx.1, hx.2]
    simp
  have hb : ‖b‖ = 1 := by
    have hi : ‖b‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have he : (∫ x, ⟪b x, b x⟫_ℝ ∂μ) = ∫ _ : R3, (1 : ℝ) ∂μ := by
        refine integral_congr_ae (h1.coeFn_toLp.mono fun x hx => ?_)
        simp only [b] at hx ⊢
        rw [hx]
        simp
      rw [he]
      simp
    nlinarith [norm_nonneg b]
  have ha : ‖a‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (hf.norm.coeFn_toLp.mono fun x hx => ?_)
    simp only [a] at hx ⊢
    rw [hx]
    simp [pow_two]
  have hCS : (∫ x, ‖f x‖ ∂μ) ≤ ‖a‖ := by
    have h := real_inner_le_norm a b
    rw [hab, hb, mul_one] at h
    exact h
  have hn : ‖∫ x, f x ∂μ‖ ≤ ‖a‖ :=
    (norm_integral_le_integral_norm _).trans hCS
  rw [← ha]
  nlinarith [norm_nonneg (∫ x, f x ∂μ), norm_nonneg a]

/-- L² convergence makes pairing with a fixed L² function continuous. -/
theorem tendsto_integral_inner_of_eLpNorm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : ℕ → R3 → E} {g h : R3 → E}
    (hf : ∀ n, MemLp (f n) 2 vol3) (hg : MemLp g 2 vol3) (hh : MemLp h 2 vol3)
    (hlim : Tendsto (fun n => eLpNorm (f n - g) 2 vol3) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ⟪f n x, h x⟫_ℝ) atTop (𝓝 (∫ x, ⟪g x, h x⟫_ℝ)) := by
  let F : ℕ → Lp E 2 vol3 := fun n => (hf n).toLp (f n)
  let G : Lp E 2 vol3 := hg.toLp g
  let H : Lp E 2 vol3 := hh.toLp h
  have hF : Tendsto F atTop (𝓝 G) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
    simp only [Function.comp_def, ENNReal.toReal_zero] at ht
    refine ht.congr fun n => ?_
    rw [show F n - G = (hf n |>.sub hg).toLp (f n - g) from (MemLp.toLp_sub _ _).symm,
      Lp.norm_toLp]
  have hpair := hF.inner (tendsto_const_nhds (x := H)) (𝕜 := ℝ)
  have he : ∀ n, ⟪F n, H⟫_ℝ = ∫ x, ⟪f n x, h x⟫_ℝ := by
    intro n
    rw [L2.inner_def]
    refine integral_congr_ae (((hf n).coeFn_toLp.and hh.coeFn_toLp).mono fun x hx => ?_)
    simp only [F, H] at hx ⊢
    rw [hx.1, hx.2]
  have he0 : ⟪G, H⟫_ℝ = ∫ x, ⟪g x, h x⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ((hg.coeFn_toLp.and hh.coeFn_toLp).mono fun x hx => ?_)
    simp only [G, H] at hx ⊢
    rw [hx.1, hx.2]
  simpa only [he, he0] using hpair

/-- The L² graph of the distributional gradient is closed. -/
theorem weakGradient_of_eLpNorm_tendsto {f : ℕ → R3 → ℝ} {G : ℕ → R3 → R3}
    {f₀ : R3 → ℝ} {G₀ : R3 → R3}
    (hf : ∀ n, MemLp (f n) 2 vol3) (hG : ∀ n, MemLp (G n) 2 vol3)
    (hf₀ : MemLp f₀ 2 vol3) (hG₀ : MemLp G₀ 2 vol3)
    (hw : ∀ n, HasWeakGradient (f n) (G n))
    (hflim : Tendsto (fun n => eLpNorm (f n - f₀) 2 vol3) atTop (𝓝 0))
    (hGlim : Tendsto (fun n => eLpNorm (G n - G₀) 2 vol3) atTop (𝓝 0)) :
    HasWeakGradient f₀ G₀ := by
  intro φ hφ hcs w
  have hdcont : Continuous (fun x => fderiv ℝ φ x w) :=
    (ContinuousLinearMap.apply ℝ ℝ w).continuous.comp (hφ.continuous_fderiv (by simp))
  have hd : MemLp (fun x => fderiv ℝ φ x w) 2 vol3 :=
    hdcont.memLp_of_hasCompactSupport (hcs.fderiv_apply ℝ w)
  have hφL2 : MemLp φ 2 vol3 := hφ.continuous.memLp_of_hasCompactSupport hcs
  have hwL2 : MemLp (fun x => φ x • w) 2 vol3 := by
    apply hφL2.of_le_mul (hφ.continuous.smul continuous_const).aestronglyMeasurable
      (c := ‖w‖)
    exact Eventually.of_forall fun x => by simp [norm_smul, mul_comm]
  have hl := tendsto_integral_inner_of_eLpNorm hf hf₀ hd hflim
  have hr := (tendsto_integral_inner_of_eLpNorm hG hG₀ hwL2 hGlim).neg
  simp only [RCLike.inner_apply, conj_trivial] at hl
  simp only [real_inner_smul_right] at hr
  have hs : ∀ n, (∫ x, fderiv ℝ φ x w * f n x) = -(∫ x, φ x * ⟪G n x, w⟫_ℝ) := by
    intro n
    simpa only [mul_comm] using hw n φ hφ hcs w
  have heq := tendsto_nhds_unique hl (hr.congr fun n => (hs n).symm)
  simpa only [mul_comm] using heq

/-- The squared-norm estimate for a nonnegative kernel of integral one. -/
theorem norm_weighted_integral_sq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {κ : R3 → ℝ} {f : R3 → E}
    (hκ : Integrable κ vol3) (hκ0 : ∀ x, 0 ≤ κ x) (hκ1 : ∫ x, κ x = 1)
    (hf : AEStronglyMeasurable f vol3)
    (hi : Integrable (fun x => κ x * ‖f x‖ ^ 2) vol3) :
    ‖∫ x, κ x • f x‖ ^ 2 ≤ ∫ x, κ x * ‖f x‖ ^ 2 := by
  let ν : Measure R3 := vol3.withDensity (fun x => ENNReal.ofReal (κ x))
  have hmeas : AEMeasurable (fun x => ENNReal.ofReal (κ x)) vol3 :=
    (ENNReal.continuous_ofReal.comp_aestronglyMeasurable hκ.aestronglyMeasurable).aemeasurable
  have hfin : ∀ᵐ x ∂vol3, ENNReal.ofReal (κ x) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  let : IsProbabilityMeasure ν := ⟨by
    change vol3.withDensity (fun x => ENNReal.ofReal (κ x)) univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hκ (Eventually.of_forall hκ0), hκ1]
    simp⟩
  have hfν : AEStronglyMeasurable f ν := hf.mono_ac (withDensity_absolutelyContinuous _ _)
  have hiν : Integrable (fun x => ‖f x‖ ^ 2) ν := by
    rw [integrable_withDensity_iff_integrable_smul₀' hmeas hfin]
    simpa only [ENNReal.toReal_ofReal (hκ0 _), smul_eq_mul] using hi
  have hLp : MemLp f 2 ν := (memLp_two_iff_integrable_sq_norm hfν).mpr hiν
  have h := norm_integral_sq_le ν hLp
  simp only [ν, integral_withDensity_eq_integral_toReal_smul₀ hmeas hfin,
    ENNReal.toReal_ofReal (hκ0 _), smul_eq_mul] at h
  exact h


/-- Averaging with a normalized smooth bump is a contraction of the squared L² norm. -/
theorem mollify_memLp_and_energy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (b : ContDiffBump (0 : R3)) {f : R3 → E} (hf : MemLp f 2 vol3) :
    MemLp (b.normed vol3 ⋆[ContinuousLinearMap.lsmul ℝ ℝ, vol3] f) 2 vol3 ∧
    (∫ x, ‖(b.normed vol3 ⋆[ContinuousLinearMap.lsmul ℝ ℝ, vol3] f) x‖ ^ 2) ≤
      ∫ x, ‖f x‖ ^ 2 := by
  let κ : R3 → ℝ := b.normed vol3
  let d : R3 → ℝ := κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, vol3] (fun x => ‖f x‖ ^ 2)
  have hκ : Integrable κ vol3 := b.integrable_normed
  have hd : Integrable d vol3 := hκ.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ)
    hf.norm.integrable_sq
  have hj : Integrable (fun p : R3 × R3 => κ p.2 * ‖f (p.1 - p.2)‖ ^ 2) (vol3.prod vol3) :=
    hκ.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ) hf.norm.integrable_sq
  have hconv : AEStronglyMeasurable (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, vol3] f) vol3 :=
    hκ.aestronglyMeasurable.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hf.aestronglyMeasurable
  have hsq : AEStronglyMeasurable
      (fun x => ‖(κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, vol3] f) x‖ ^ 2) vol3 :=
    (continuous_norm.pow 2).comp_aestronglyMeasurable hconv
  have hbound : ∀ᵐ x ∂vol3, ‖(κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, vol3] f) x‖ ^ 2 ≤ d x := by
    filter_upwards [hj.prod_right_ae] with x hx
    exact norm_weighted_integral_sq_le hκ b.nonneg_normed b.integral_normed
      (hf.aestronglyMeasurable.comp_measurePreserving (vol3.measurePreserving_sub_left x)) hx
  have hsqI : Integrable (fun x => ‖(κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, vol3] f) x‖ ^ 2) vol3 :=
    hd.mono' hsq (hbound.mono fun x hx => by simpa only [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)] using hx)
  refine ⟨(memLp_two_iff_integrable_sq_norm hconv).mpr hsqI, ?_⟩
  calc
    _ ≤ ∫ x, d x := integral_mono_ae hsqI hd hbound
    _ = _ := by
      have h := MeasureTheory.integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ)
        hκ hf.norm.integrable_sq
      simpa only [d, κ, ContinuousLinearMap.lsmul_apply, smul_eq_mul, b.integral_normed,
        one_mul] using h

/-- Vanishing squared L² integrals imply vanishing L² seminorms. -/
theorem tendsto_eLpNorm_two_of_energy {E : Type*} [NormedAddCommGroup E]
    {f : ℕ → R3 → E} (hf : ∀ n, MemLp (f n) 2 vol3)
    (hlim : Tendsto (fun n => ∫ x, ‖f n x‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) 2 vol3) atTop (𝓝 0) := by
  have he : ∀ n, eLpNorm (f n) 2 vol3 = ENNReal.ofReal (Real.sqrt (∫ x, ‖f n x‖ ^ 2)) := by
    intro n
    rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) (hf n)]
    norm_num [Real.sqrt_eq_rpow]
  simp_rw [he]
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim.sqrt
  simpa [Function.comp_def] using h

/-- A normalized bump average obeys the same uniform bound as its argument. -/
theorem mollify_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (b : ContDiffBump (0 : R3)) {g : R3 → E} {C : ℝ}
    (hg : AEStronglyMeasurable g vol3) (hC : ∀ x, ‖g x‖ ≤ C) (x : R3) :
    ‖(b.normed vol3 ⋆[ContinuousLinearMap.lsmul ℝ ℝ, vol3] g) x‖ ≤ C := by
  have hgl : LocallyIntegrable g vol3 :=
    (memLp_top_of_bound hg C (Eventually.of_forall hC)).locallyIntegrable le_top
  have hi : Integrable (fun y => b.normed vol3 y • g (x - y)) vol3 :=
    ((b.hasCompactSupport_normed (μ := vol3)).convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ) b.continuous_normed hgl) x
  change ‖∫ y, b.normed vol3 y • g (x - y)‖ ≤ C
  calc
    _ ≤ ∫ y, ‖b.normed vol3 y • g (x - y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, b.normed vol3 y * C := by
      refine integral_mono_ae hi.norm (b.integrable_normed.mul_const C) ?_
      exact Eventually.of_forall fun y => by
        change ‖b.normed vol3 y • g (x - y)‖ ≤ b.normed vol3 y * C
        rw [norm_smul, Real.norm_of_nonneg (b.nonneg_normed y)]
        exact mul_le_mul_of_nonneg_left (hC _) (b.nonneg_normed y)
    _ = C := by rw [integral_mul_const, b.integral_normed, one_mul]

/-- Smooth bump averages tend to a continuous compactly supported function in L². -/
theorem mollify_cc_tendsto {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (b : ℕ → ContDiffBump (0 : R3))
    (hb : ∀ n, (b n).rOut ≤ 1) (hbr : Tendsto (fun n => (b n).rOut) atTop (𝓝 0))
    {g : R3 → E} (hg : Continuous g) (hgc : HasCompactSupport g) :
    Tendsto (fun n => eLpNorm ((b n).normed vol3 ⋆[ContinuousLinearMap.lsmul ℝ ℝ, vol3] g - g)
      2 vol3) atTop (𝓝 0) := by
  let K : Set R3 := Metric.closedBall (0 : R3) 1 + tsupport g
  have hK : IsCompact K := (isCompact_closedBall (0 : R3) 1).add hgc
  obtain ⟨C, hC⟩ := (hgc.isCompact_range hg).isBounded.exists_norm_le
  have hCg : ∀ x, ‖g x‖ ≤ C := fun x => hC _ ⟨x, rfl⟩
  have hC0 : 0 ≤ C := (norm_nonneg (g 0)).trans (hCg 0)
  have hsG : Function.support g ⊆ K := by
    intro x hx
    exact ⟨0, by simp, x, subset_closure hx, by simp⟩
  have hs : ∀ n, Function.support
      ((b n).normed vol3 ⋆[ContinuousLinearMap.lsmul ℝ ℝ, vol3] g) ⊆ K := by
    intro n x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := MeasureTheory.support_convolution_subset
      (ContinuousLinearMap.lsmul ℝ ℝ) hx
    refine ⟨y, ?_, z, subset_closure hz, rfl⟩
    have hyb : y ∈ Metric.ball (0 : R3) (b n).rOut := by
      rwa [(b n).support_normed_eq] at hy
    exact Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hyb).le.trans (hb n))
  have hgm : MemLp g 2 vol3 := hg.memLp_of_hasCompactSupport hgc
  have hm : ∀ n, MemLp
      ((b n).normed vol3 ⋆[ContinuousLinearMap.lsmul ℝ ℝ, vol3] g - g) 2 vol3 :=
    fun n => (mollify_memLp_and_energy (b n) hgm).1.sub hgm
  apply tendsto_eLpNorm_two_of_energy hm
  have hboundI : Integrable (K.indicator (fun _ : R3 => (2 * C) ^ 2)) vol3 := by
    rw [integrable_indicator_iff hK.measurableSet]
    exact integrableOn_const hK.measure_lt_top.ne
  have ht := tendsto_integral_of_dominated_convergence
    (K.indicator (fun _ : R3 => (2 * C) ^ 2))
    (fun n => (continuous_norm.pow 2).comp_aestronglyMeasurable (hm n).aestronglyMeasurable)
    hboundI (fun n => ?_) (f := fun _ => (0 : ℝ)) ?_
  · simpa using ht
  · exact Eventually.of_forall fun x => by
      simp only [Pi.pow_apply]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
        have hn := norm_sub_le
          (((b n).normed vol3 ⋆[ContinuousLinearMap.lsmul ℝ ℝ, vol3] g) x) (g x)
        have hc := mollify_norm_le (b n) hg.aestronglyMeasurable hCg x
        have hgx := hCg x
        change ‖((b n).normed vol3 ⋆[ContinuousLinearMap.lsmul ℝ ℝ, vol3] g) x - g x‖ ^ 2 ≤ _
        nlinarith [norm_nonneg (((b n).normed vol3 ⋆[ContinuousLinearMap.lsmul ℝ ℝ, vol3] g) x - g x)]
      · rw [indicator_of_notMem hx]
        have hgx : g x = 0 := Function.notMem_support.mp (fun h => hx (hsG h))
        have hnx : ((b n).normed vol3 ⋆[ContinuousLinearMap.lsmul ℝ ℝ, vol3] g) x = 0 :=
          Function.notMem_support.mp (fun h => hx (hs n h))
        simp [Pi.sub_apply, hgx, hnx]
  · exact Eventually.of_forall fun x => by
      have h := (ContDiffBump.convolution_tendsto_right_of_continuous
        (μ := vol3) hbr hg x).sub_const (g x)
      have hp := h.norm.pow 2
      simpa using hp

/-- The L² seminorm is the square root of the squared-norm integral. -/
theorem eLpNorm_two_eq_sqrt {E : Type*} [NormedAddCommGroup E] {f : R3 → E}
    (hf : MemLp f 2 vol3) :
    eLpNorm f 2 vol3 = ENNReal.ofReal (Real.sqrt (∫ x, ‖f x‖ ^ 2)) := by
  rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) hf]
  norm_num [Real.sqrt_eq_rpow]

/-- Smooth bump averaging is an L² seminorm contraction. -/
theorem mollify_eLpNorm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (b : ContDiffBump (0 : R3)) {f : R3 → E} (hf : MemLp f 2 vol3) :
    eLpNorm (b.normed vol3 ⋆[ContinuousLinearMap.lsmul ℝ ℝ, vol3] f) 2 vol3 ≤ eLpNorm f 2 vol3 := by
  obtain ⟨hc, he⟩ := mollify_memLp_and_energy b hf
  rw [eLpNorm_two_eq_sqrt hc, eLpNorm_two_eq_sqrt hf]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt he)

/-- Normalized smooth bump averages converge strongly in L² for every L² function. -/
theorem mollify_L2_tendsto {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (b : ℕ → ContDiffBump (0 : R3))
    (hb : ∀ n, (b n).rOut ≤ 1) (hbr : Tendsto (fun n => (b n).rOut) atTop (𝓝 0))
    {f : R3 → E} (hf : MemLp f 2 vol3) :
    Tendsto (fun n => eLpNorm ((b n).normed vol3 ⋆[ContinuousLinearMap.lsmul ℝ ℝ, vol3] f - f)
      2 vol3) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨r, hr0, hrpos, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have hr : 0 < r := ENNReal.ofReal_pos.mp hrpos
  have hδ : ENNReal.ofReal (r / 3) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  obtain ⟨g, hgc, hfg, hg, hgm⟩ := hf.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) hδ
  have hcc := (ENNReal.tendsto_nhds_zero.mp (mollify_cc_tendsto b hb hbr hg hgc))
    (ENNReal.ofReal (r / 3)) (ENNReal.ofReal_pos.mpr (by positivity))
  filter_upwards [hcc] with n hn
  have hExf := ((b n).hasCompactSupport_normed (μ := vol3)).convolutionExists_left
    (ContinuousLinearMap.lsmul ℝ ℝ) ((b n).continuous_normed (μ := vol3)) (hf.locallyIntegrable (by norm_num))
  have hExg := ((b n).hasCompactSupport_normed (μ := vol3)).convolutionExists_left
    (ContinuousLinearMap.lsmul ℝ ℝ) ((b n).continuous_normed (μ := vol3)) (hg.locallyIntegrable (μ := vol3))
  have hdiff : (b n).normed vol3 ⋆[ContinuousLinearMap.lsmul ℝ ℝ, vol3] (f - g) =
      ((b n).normed vol3 ⋆[ContinuousLinearMap.lsmul ℝ ℝ, vol3] f) -
      ((b n).normed vol3 ⋆[ContinuousLinearMap.lsmul ℝ ℝ, vol3] g) := by
    funext x
    change (∫ y, (b n).normed vol3 y • (f - g) (x - y)) =
      (∫ y, (b n).normed vol3 y • f (x - y)) - (∫ y, (b n).normed vol3 y • g (x - y))
    simp only [Pi.sub_apply, smul_sub]
    exact integral_sub (hExf x) (hExg x)
  have hdec : ((b n).normed vol3 ⋆[ContinuousLinearMap.lsmul ℝ ℝ, vol3] f) - f =
      (((b n).normed vol3 ⋆[ContinuousLinearMap.lsmul ℝ ℝ, vol3] (f - g)) +
        (((b n).normed vol3 ⋆[ContinuousLinearMap.lsmul ℝ ℝ, vol3] g) - g)) + (g - f) := by
    rw [hdiff]
    abel
  have hrev : eLpNorm (g - f) 2 vol3 = eLpNorm (f - g) 2 vol3 := by
    rw [show g - f = -(f - g) by abel, eLpNorm_neg]
  calc
    _ = _ := congrArg (fun u : R3 → E => eLpNorm u 2 vol3) hdec
    _ ≤ (eLpNorm ((b n).normed vol3 ⋆[ContinuousLinearMap.lsmul ℝ ℝ, vol3] (f - g)) 2 vol3 +
        eLpNorm (((b n).normed vol3 ⋆[ContinuousLinearMap.lsmul ℝ ℝ, vol3] g) - g) 2 vol3) +
        eLpNorm (g - f) 2 vol3 :=
      (eLpNorm_add_le
        (f := ((b n).normed vol3 ⋆[ContinuousLinearMap.lsmul ℝ ℝ, vol3] (f - g)) +
          (((b n).normed vol3 ⋆[ContinuousLinearMap.lsmul ℝ ℝ, vol3] g) - g))
        (g := g - f) (p := 2) (μ := vol3) (by norm_num)).trans
        (add_le_add (eLpNorm_add_le
          (f := (b n).normed vol3 ⋆[ContinuousLinearMap.lsmul ℝ ℝ, vol3] (f - g))
          (g := ((b n).normed vol3 ⋆[ContinuousLinearMap.lsmul ℝ ℝ, vol3] g) - g)
          (p := 2) (μ := vol3) (by norm_num)) le_rfl)
    _ ≤ (ENNReal.ofReal (r / 3) + ENNReal.ofReal (r / 3)) + ENNReal.ofReal (r / 3) := by
      exact add_le_add (add_le_add ((mollify_eLpNorm_le (b n) (hf.sub hgm)).trans hfg) hn)
        (hrev.le.trans hfg)
    _ ≤ ε := by
      rw [← ENNReal.ofReal_add (by positivity : 0 ≤ r / 3) (by positivity : 0 ≤ r / 3),
        ← ENNReal.ofReal_add (by positivity : 0 ≤ r / 3 + r / 3) (by positivity : 0 ≤ r / 3)]
      have hsum : r / 3 + r / 3 + r / 3 = r := by ring
      rw [hsum]
      exact hrε.le

/-- A reflected smooth kernel is an admissible weak-gradient test. -/
theorem weakGradient_reflected_kernel {f : R3 → ℝ} {G : R3 → R3}
    (hw : HasWeakGradient f G) (κ : R3 → ℝ) (hκ : ContDiff ℝ ∞ κ)
    (hκc : HasCompactSupport κ) (x w : R3) :
    (∫ y, f y * fderiv ℝ κ (x - y) w) = ∫ y, ⟪G y, w⟫_ℝ * κ (x - y) := by
  have hc : ContDiff ℝ ∞ (fun y : R3 => κ (x - y)) :=
    hκ.comp (contDiff_const.sub contDiff_id)
  have hcs : HasCompactSupport (fun y : R3 => κ (x - y)) :=
    hκc.comp_homeomorph (Homeomorph.subLeft x)
  have hd : ∀ y : R3, fderiv ℝ (fun z : R3 => κ (x - z)) y w =
      -fderiv ℝ κ (x - y) w := by
    intro y
    have h := (hκ.differentiable (by simp) (x - y)).hasFDerivAt.comp y
      ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
    have h' : HasFDerivAt (fun z : R3 => κ (x - z))
        ((fderiv ℝ κ (x - y)).comp (0 - ContinuousLinearMap.id ℝ R3)) y := by
      simpa only [Function.comp_def] using h
    rw [h'.fderiv]
    simp
  have h := hw _ hc hcs w
  simp only [hd, mul_neg, integral_neg] at h
  exact neg_inj.mp h

/-- The gradient of a mollified H¹ function is the mollification of its weak gradient. -/
theorem gradient_mollify {f : R3 → ℝ} {G : R3 → R3}
    (hf : MemLp f 2 vol3) (hG : MemLp G 2 vol3) (hw : HasWeakGradient f G)
    (b : ContDiffBump (0 : R3)) (x : R3) :
    gradient (b.normed vol3 ⋆[ContinuousLinearMap.lsmul ℝ ℝ, vol3] f) x =
      (b.normed vol3 ⋆[ContinuousLinearMap.lsmul ℝ ℝ, vol3] G) x := by
  let κ : R3 → ℝ := b.normed vol3
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hκ : ContDiff ℝ ∞ κ := b.contDiff_normed
  have hκc : HasCompactSupport κ := b.hasCompactSupport_normed
  have hder := hκc.hasFDerivAt_convolution_left L (hκ.of_le (by simp))
    (hf.locallyIntegrable (by norm_num)) x
  have hiD : Integrable
      (fun y => (L.precompL R3) (fderiv ℝ κ y) (f (x - y))) vol3 :=
    ((hκc.fderiv ℝ).convolutionExists_left (L.precompL R3)
      (hκ.continuous_fderiv (by simp)) (hf.locallyIntegrable (by norm_num))) x
  have hiG : Integrable (fun y => κ y • G (x - y)) vol3 :=
    (hκc.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      hκ.continuous (hG.locallyIntegrable (by norm_num))) x
  apply ext_inner_right ℝ
  intro w
  calc
    ⟪gradient (κ ⋆[L, vol3] f) x, w⟫_ℝ = ∫ y, fderiv ℝ κ y w * f (x - y) := by
      rw [inner_gradient_left, hder.fderiv]
      change (∫ y, (L.precompL R3) (fderiv ℝ κ y) (f (x - y))) w = _
      rw [ContinuousLinearMap.integral_apply hiD]
      simp [L]
    _ = ∫ y, f y * fderiv ℝ κ (x - y) w := by
      rw [← integral_sub_left_eq_self (fun y => fderiv ℝ κ y w * f (x - y)) vol3 x]
      simp only [sub_sub_cancel]
      apply integral_congr_ae
      exact Eventually.of_forall fun y => mul_comm _ _
    _ = ∫ y, ⟪G y, w⟫_ℝ * κ (x - y) := weakGradient_reflected_kernel hw κ hκ hκc x w
    _ = ⟪(κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, vol3] G) x, w⟫_ℝ := by
      conv_rhs => rw [real_inner_comm]
      change _ = ⟪w, ∫ y, κ y • G (x - y)⟫_ℝ
      rw [← integral_inner hiG]
      simp only [real_inner_smul_right]
      rw [← integral_sub_left_eq_self (fun y => κ y * ⟪w, G (x - y)⟫_ℝ) vol3 x]
      simp only [sub_sub_cancel]
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by simp only [real_inner_comm, mul_comm]

/-- Mollification produces a smooth H¹ function with the convolved weak gradient. -/
theorem mollify_isH1Gradient {f : R3 → ℝ} {G : R3 → R3}
    (hf : IsH1Gradient f G) (b : ContDiffBump (0 : R3)) :
    IsH1Gradient (b.normed vol3 ⋆[ContinuousLinearMap.lsmul ℝ ℝ, vol3] f)
      (b.normed vol3 ⋆[ContinuousLinearMap.lsmul ℝ ℝ, vol3] G) := by
  have hC : ContDiff ℝ ∞ (b.normed vol3 ⋆[ContinuousLinearMap.lsmul ℝ ℝ, vol3] f) :=
    (b.hasCompactSupport_normed (μ := vol3)).contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) b.contDiff_normed (hf.1.locallyIntegrable (by norm_num))
  refine ⟨(mollify_memLp_and_energy b hf.1).1, (mollify_memLp_and_energy b hf.2.1).1, ?_⟩
  have hw := classical_hasWeakGradient hC
  have he : gradient (b.normed vol3 ⋆[ContinuousLinearMap.lsmul ℝ ℝ, vol3] f) =
      (b.normed vol3 ⋆[ContinuousLinearMap.lsmul ℝ ℝ, vol3] G) :=
    funext fun x => gradient_mollify hf.1 hf.2.1 hf.2.2 b x
  rwa [he] at hw

/-- Finite Cauchy–Schwarz for a linear combination of vectors. -/
theorem norm_sum_smul_sq_le {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a : ι → ℝ) (v : ι → E) :
    ‖∑ i, a i • v i‖ ^ 2 ≤ (∑ i, a i ^ 2) * ∑ i, ‖v i‖ ^ 2 := by
  classical
  have hn := norm_sum_le Finset.univ (fun i => a i • v i)
  simp only [norm_smul, Real.norm_eq_abs] at hn
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |a i|) (fun i => ‖v i‖)
  simp only [sq_abs] at hCS
  have hs : 0 ≤ ∑ i, |a i| * ‖v i‖ :=
    Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)
  nlinarith [norm_nonneg (∑ i, a i • v i)]

/-- The regularized norm coefficients have squared Euclidean norm at most one,
including the totalized value when both ε and every component vanish. -/
theorem sum_regularized_coeff_sq_le_one {ι : Type*} [Fintype ι] (ε : ℝ) (a : ι → ℝ) :
    ∑ i, (a i / Real.sqrt (ε ^ 2 + ∑ j, a j ^ 2)) ^ 2 ≤ 1 := by
  classical
  have hS : 0 ≤ ∑ j, a j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hD : 0 ≤ ε ^ 2 + ∑ j, a j ^ 2 := add_nonneg (sq_nonneg ε) hS
  by_cases hz : ε ^ 2 + ∑ j, a j ^ 2 = 0
  · simp [hz]
  · have hp : 0 < ε ^ 2 + ∑ j, a j ^ 2 := lt_of_le_of_ne hD (Ne.symm hz)
    simp_rw [div_pow]
    rw [← Finset.sum_div, Real.sq_sqrt hD]
    apply (div_le_one hp).mpr
    linarith [sq_nonneg ε]

/-- Each individual regularized norm coefficient is bounded by one. -/
theorem abs_regularized_coeff_le_one {ι : Type*} [Fintype ι] (ε : ℝ) (a : ι → ℝ) (i : ι) :
    |a i / Real.sqrt (ε ^ 2 + ∑ j, a j ^ 2)| ≤ 1 := by
  classical
  have hsum := sum_regularized_coeff_sq_le_one ε a
  have hi : (a i / Real.sqrt (ε ^ 2 + ∑ j, a j ^ 2)) ^ 2 ≤
      ∑ j, (a j / Real.sqrt (ε ^ 2 + ∑ k, a k ^ 2)) ^ 2 :=
    Finset.single_le_sum
      (fun j _ => sq_nonneg (a j / Real.sqrt (ε ^ 2 + ∑ k, a k ^ 2))) (Finset.mem_univ i)
  have hs : |a i / Real.sqrt (ε ^ 2 + ∑ j, a j ^ 2)| ^ 2 ≤ 1 := by
    rw [sq_abs]
    exact hi.trans hsum
  nlinarith [abs_nonneg (a i / Real.sqrt (ε ^ 2 + ∑ j, a j ^ 2))]

/-- The regularized norm-gradient formula contracts the total gradient energy pointwise. -/
theorem regularized_gradient_bound {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ε : ℝ) (a : ι → ℝ) (v : ι → E) :
    ‖∑ i, (a i / Real.sqrt (ε ^ 2 + ∑ j, a j ^ 2)) • v i‖ ^ 2 ≤ ∑ i, ‖v i‖ ^ 2 := by
  have h := norm_sum_smul_sq_le (fun i => a i / Real.sqrt (ε ^ 2 + ∑ j, a j ^ 2)) v
  have hc := sum_regularized_coeff_sq_le_one ε a
  have hv : 0 ≤ ∑ i, ‖v i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  exact h.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hc hv)

/-- Square-root regularization that vanishes on the zero vector, hence stays in L². -/
def rootReg {ι : Type*} [Fintype ι] (ε : ℝ) (f : ι → R3 → ℝ) (x : R3) : ℝ :=
  Real.sqrt (ε ^ 2 + ∑ i, f i x ^ 2) - |ε|

/-- The candidate gradient of the regularized square root; division at zero is totalized. -/
def rootGrad {ι : Type*} [Fintype ι] (ε : ℝ) (f : ι → R3 → ℝ)
    (G : ι → R3 → R3) (x : R3) : R3 :=
  ∑ i, (f i x / Real.sqrt (ε ^ 2 + ∑ j, f j x ^ 2)) • G i x

/-- The regularized root is nonnegative. -/
theorem rootReg_nonneg {ι : Type*} [Fintype ι] (ε : ℝ) (f : ι → R3 → ℝ) (x : R3) :
    0 ≤ rootReg ε f x := by
  have hs : 0 ≤ ∑ i, f i x ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h := Real.sqrt_le_sqrt (show ε ^ 2 ≤ ε ^ 2 + ∑ i, f i x ^ 2 by linarith)
  rw [Real.sqrt_sq_eq_abs] at h
  exact sub_nonneg.mpr h

/-- The regularized root is bounded by the unregularized Euclidean norm. -/
theorem rootReg_le_sqrt {ι : Type*} [Fintype ι] (ε : ℝ) (f : ι → R3 → ℝ) (x : R3) :
    rootReg ε f x ≤ Real.sqrt (∑ i, f i x ^ 2) := by
  have hs : 0 ≤ ∑ i, f i x ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hd : 0 ≤ ε ^ 2 + ∑ i, f i x ^ 2 := add_nonneg (sq_nonneg ε) hs
  have hds := Real.sq_sqrt hd
  have hss := Real.sq_sqrt hs
  have ha := sq_abs ε
  have hpos := mul_nonneg (abs_nonneg ε) (Real.sqrt_nonneg (∑ i, f i x ^ 2))
  dsimp [rootReg]
  nlinarith [Real.sqrt_nonneg (ε ^ 2 + ∑ i, f i x ^ 2),
    Real.sqrt_nonneg (∑ i, f i x ^ 2), abs_nonneg ε]

/-- The sum of the absolute components dominates the regularized root. -/
theorem rootReg_le_sum_abs {ι : Type*} [Fintype ι] (ε : ℝ) (f : ι → R3 → ℝ) (x : R3) :
    rootReg ε f x ≤ ∑ i, |f i x| := by
  apply (rootReg_le_sqrt ε f x).trans
  apply Real.sqrt_le_iff.mpr
  refine ⟨Finset.sum_nonneg (fun i _ => abs_nonneg _), ?_⟩
  have h := Finset.sum_sq_le_sq_sum_of_nonneg (fun i (_ : i ∈ Finset.univ) => abs_nonneg (f i x))
  simpa only [sq_abs] using h

/-- Away from ε = 0 the regularized root of smooth components is smooth. -/
theorem rootReg_contDiff {ι : Type*} [Fintype ι] {ε : ℝ} (hε : ε ≠ 0)
    {f : ι → R3 → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i)) : ContDiff ℝ ∞ (rootReg ε f) := by
  have hs : ContDiff ℝ ∞ (fun x : R3 => ε ^ 2 + ∑ i, f i x ^ 2) :=
    contDiff_const.add (ContDiff.sum (fun i (_ : i ∈ Finset.univ) => (hf i).pow 2))
  apply (hs.sqrt ?_).sub contDiff_const
  intro x
  exact ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hε)
    (Finset.sum_nonneg (fun i _ => sq_nonneg (f i x))))

/-- The classical gradient of the regularized root is the stated finite sum. -/
theorem gradient_rootReg {ι : Type*} [Fintype ι] {ε : ℝ} (hε : ε ≠ 0)
    {f : ι → R3 → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i)) (x : R3) :
    gradient (rootReg ε f) x = rootGrad ε f (fun i => gradient (f i)) x := by
  classical
  have hD : 0 < ε ^ 2 + ∑ i, f i x ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hε)
      (Finset.sum_nonneg (fun i _ => sq_nonneg (f i x)))
  have hd : Real.sqrt (ε ^ 2 + ∑ i, f i x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  have hsq : ∀ i, HasFDerivAt (fun y => f i y ^ 2) ((2 * f i x) • fderiv ℝ (f i) x) x := by
    intro i
    simpa using ((hf i).differentiable (by simp) x).hasFDerivAt.pow 2
  have hs : HasFDerivAt (fun y => ε ^ 2 + ∑ i, f i y ^ 2)
      (∑ i, (2 * f i x) • fderiv ℝ (f i) x) x := by
    exact (HasFDerivAt.fun_sum (fun i (_ : i ∈ Finset.univ) => hsq i)).const_add (ε ^ 2)
  have hr : HasFDerivAt (rootReg ε f)
      ((1 / (2 * Real.sqrt (ε ^ 2 + ∑ i, f i x ^ 2))) •
        (∑ i, (2 * f i x) • fderiv ℝ (f i) x)) x :=
    (hs.sqrt hD.ne').sub_const |ε|
  apply ext_inner_right ℝ
  intro w
  simp only [rootGrad, sum_inner, real_inner_smul_left, inner_gradient_left]
  rw [hr.fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  field_simp

/-- A bounded measurable real coefficient preserves L². -/
theorem memLp_smul_of_abs_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : R3 → ℝ} {v : R3 → E} {C : ℝ}
    (ha : AEStronglyMeasurable a vol3) (hv : MemLp v 2 vol3)
    (hb : ∀ᵐ x ∂vol3, |a x| ≤ C) : MemLp (fun x => a x • v x) 2 vol3 := by
  apply hv.of_le_mul (ha.smul hv.aestronglyMeasurable) (c := C)
  filter_upwards [hb] with x hx
  simpa only [Pi.smul_apply', norm_smul, Real.norm_eq_abs] using mul_le_mul_of_nonneg_right hx (norm_nonneg (v x))

/-- The regularized root of finitely many L² functions is in L². -/
theorem rootReg_memLp {ι : Type*} [Fintype ι] (ε : ℝ) {f : ι → R3 → ℝ}
    (hf : ∀ i, MemLp (f i) 2 vol3) : MemLp (rootReg ε f) 2 vol3 := by
  have hm : AEMeasurable (rootReg ε f) vol3 := by
    apply AEMeasurable.sub _ aemeasurable_const
    exact (aemeasurable_const.add (Finset.aemeasurable_fun_sum Finset.univ
      fun i _ => (hf i).aemeasurable.pow_const 2)).sqrt
  have hs : MemLp (fun x => ∑ i, |f i x|) 2 vol3 :=
    memLp_finsetSum Finset.univ (fun i _ => (hf i).norm)
  apply hs.of_le_mul hm.aestronglyMeasurable (c := 1)
  exact Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (rootReg_nonneg ε f x), one_mul,
      Real.norm_of_nonneg (Finset.sum_nonneg (fun i _ => abs_nonneg (f i x)))]
    exact rootReg_le_sum_abs ε f x

/-- The candidate root gradient is in L² whenever its component gradients are. -/
theorem rootGrad_memLp {ι : Type*} [Fintype ι] (ε : ℝ) {f : ι → R3 → ℝ}
    {G : ι → R3 → R3} (hf : ∀ i, AEStronglyMeasurable (f i) vol3)
    (hG : ∀ i, MemLp (G i) 2 vol3) : MemLp (rootGrad ε f G) 2 vol3 := by
  apply memLp_finsetSum Finset.univ
  intro i _
  refine memLp_smul_of_abs_le (C := 1) ?_ (hG i) ?_
  · exact ((hf i).aemeasurable.div (((aemeasurable_const (b := ε ^ 2)).add
      (Finset.aemeasurable_fun_sum Finset.univ fun j _ => (hf j).aemeasurable.pow_const 2)).sqrt)).aestronglyMeasurable
  · exact Eventually.of_forall fun x => abs_regularized_coeff_le_one ε (fun j => f j x) i

/-- Smooth regularized roots satisfy the H¹ identity with the explicit gradient. -/
theorem rootReg_smooth_isH1Gradient {ι : Type*} [Fintype ι] {ε : ℝ} (hε : ε ≠ 0)
    {f : ι → R3 → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hL2 : ∀ i, MemLp (f i) 2 vol3) (hG : ∀ i, MemLp (gradient (f i)) 2 vol3) :
    IsH1Gradient (rootReg ε f) (rootGrad ε f (fun i => gradient (f i))) := by
  refine ⟨rootReg_memLp ε hL2,
    rootGrad_memLp ε (fun i => (hL2 i).aestronglyMeasurable) hG, ?_⟩
  have hw := classical_hasWeakGradient (rootReg_contDiff hε hf)
  exact hw.congr_ae (Eventually.of_forall fun _ => rfl)
    (Eventually.of_forall fun x => gradient_rootReg hε hf x)

/-- Dominated almost-everywhere convergence implies L² convergence. -/
theorem eLpNorm_tendsto_of_dominated {E : Type*} [NormedAddCommGroup E]
    {v : ℕ → R3 → E} {D : R3 → ℝ} (hv : ∀ n, MemLp (v n) 2 vol3)
    (hD : Integrable D vol3) (hb : ∀ n, ∀ᵐ x ∂vol3, ‖v n x‖ ^ 2 ≤ D x)
    (ht : ∀ᵐ x ∂vol3, Tendsto (fun n => v n x) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (v n) 2 vol3) atTop (𝓝 0) := by
  apply tendsto_eLpNorm_two_of_energy hv
  have h := tendsto_integral_of_dominated_convergence D
    (fun n => (continuous_norm.pow 2).comp_aestronglyMeasurable (hv n).aestronglyMeasurable)
    hD (fun n => (hb n).mono fun x hx => by simpa only [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)] using hx)
    (f := fun _ => (0 : ℝ)) (ht.mono fun x hx => by simpa using hx.norm.pow 2)
  simpa using h

/-- Bounded coefficients converging almost everywhere may multiply a fixed L² vector. -/
theorem smul_fixed_eLpNorm_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℕ → R3 → ℝ} {v : R3 → E} {C : ℝ}
    (ha : ∀ n, AEStronglyMeasurable (a n) vol3) (hv : MemLp v 2 vol3)
    (hb : ∀ n, ∀ᵐ x ∂vol3, |a n x| ≤ C)
    (ht : ∀ᵐ x ∂vol3, Tendsto (fun n => a n x) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => a n x • v x) 2 vol3) atTop (𝓝 0) := by
  apply eLpNorm_tendsto_of_dominated
    (fun n => memLp_smul_of_abs_le (ha n) hv (hb n)) (hv.norm.integrable_sq.const_mul (C ^ 2))
  · intro n
    filter_upwards [hb n] with x hx
    rw [norm_smul, Real.norm_eq_abs, mul_pow]
    have hsq : |a n x| ^ 2 ≤ C ^ 2 := by nlinarith [abs_nonneg (a n x)]
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  · filter_upwards [ht] with x hx
    simpa using hx.smul (tendsto_const_nhds (x := v x))

/-- Finite sums preserve convergence to zero in the L² seminorm. -/
theorem sum_eLpNorm_tendsto {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    {v : ι → ℕ → R3 → E}
    (ht : ∀ i, Tendsto (fun n => eLpNorm (v i n) 2 vol3) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => ∑ i, v i n x) 2 vol3) atTop (𝓝 0) := by
  have hs := tendsto_finsetSum Finset.univ (fun i _ => ht i)
  simp only [Finset.sum_const_zero] at hs
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => bot_le)
  intro n
  have he : (fun x => ∑ i, v i n x) = ∑ i, v i n := by
    ext x
    simp
  dsimp only
  rw [he]
  exact eLpNorm_sum_le (f := fun i => v i n) (s := Finset.univ) (p := 2) (μ := vol3) (by norm_num)

/-- A contraction coefficient preserves L² convergence to zero. -/
theorem smul_small_eLpNorm_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℕ → R3 → ℝ} {v : ℕ → R3 → E}
    (hm : ∀ n, AEStronglyMeasurable (fun x => a n x • v n x) vol3)
    (hb : ∀ n, ∀ᵐ x ∂vol3, |a n x| ≤ 1)
    (ht : Tendsto (fun n => eLpNorm (v n) 2 vol3) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => a n x • v n x) 2 vol3) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le)
  intro n
  apply eLpNorm_mono_ae (hm n)
  filter_upwards [hb n] with x hx
  rw [norm_smul, Real.norm_eq_abs]
  simpa using mul_le_mul_of_nonneg_right hx (norm_nonneg (v n x))

/-- Strong L² convergence of vectors and bounded pointwise convergence of coefficients
imply strong convergence of their products. -/
theorem smul_varying_eLpNorm_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℕ → R3 → ℝ} {a₀ : R3 → ℝ} {v : ℕ → R3 → E} {v₀ : R3 → E}
    (ha : ∀ n, AEStronglyMeasurable (a n) vol3) (ha₀ : AEStronglyMeasurable a₀ vol3)
    (hv : ∀ n, MemLp (v n) 2 vol3) (hv₀ : MemLp v₀ 2 vol3)
    (hb : ∀ n, ∀ᵐ x ∂vol3, |a n x| ≤ 1) (hb₀ : ∀ᵐ x ∂vol3, |a₀ x| ≤ 1)
    (hat : ∀ᵐ x ∂vol3, Tendsto (fun n => a n x) atTop (𝓝 (a₀ x)))
    (hvt : Tendsto (fun n => eLpNorm (v n - v₀) 2 vol3) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm ((fun x => a n x • v n x) - (fun x => a₀ x • v₀ x)) 2 vol3)
      atTop (𝓝 0) := by
  have h₁ := smul_small_eLpNorm_tendsto
    (fun n => (ha n).smul ((hv n).sub hv₀).aestronglyMeasurable) hb hvt
  have h₂ := smul_fixed_eLpNorm_tendsto (fun n => (ha n).sub ha₀) hv₀ (C := 2)
    (fun n => by
      filter_upwards [hb n, hb₀] with x hx hy
      exact (abs_sub (a n x) (a₀ x)).trans (by linarith))
    (hat.mono fun x hx => by simpa using hx.sub_const (a₀ x))
  have ht := h₁.add h₂
  simp only [zero_add] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le)
  intro n
  have he : ((fun x => a n x • v n x) - (fun x => a₀ x • v₀ x)) =
      (fun x => a n x • (v n - v₀) x) + (fun x => (a n x - a₀ x) • v₀ x) := by
    ext x
    simp only [Pi.sub_apply, Pi.add_apply, smul_sub, sub_smul]
    abel
  dsimp only
  rw [he]
  exact eLpNorm_add_le (f := fun x => a n x • (v n - v₀) x)
    (g := fun x => (a n x - a₀ x) • v₀ x) (p := 2) (μ := vol3) (by norm_num)

/-- The regularized Euclidean root is a contraction in its component vector. -/
theorem rootReg_sub_sq_le {ι : Type*} [Fintype ι] (ε : ℝ)
    (f g : ι → R3 → ℝ) (x : R3) :
    (rootReg ε f x - rootReg ε g x) ^ 2 ≤ ∑ i, (f i x - g i x) ^ 2 := by
  let A : EuclideanSpace ℝ (Option ι) := WithLp.toLp 2 (fun i => i.elim ε (fun j => f j x))
  let B : EuclideanSpace ℝ (Option ι) := WithLp.toLp 2 (fun i => i.elim ε (fun j => g j x))
  have hA : ‖A‖ = Real.sqrt (ε ^ 2 + ∑ i, f i x ^ 2) := by
    simp [EuclideanSpace.norm_eq, A, Fintype.sum_option, add_comm]
  have hB : ‖B‖ = Real.sqrt (ε ^ 2 + ∑ i, g i x ^ 2) := by
    simp [EuclideanSpace.norm_eq, B, Fintype.sum_option, add_comm]
  have hAB : ‖A - B‖ ^ 2 = ∑ i, (f i x - g i x) ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, A, B, Fintype.sum_option]
  have h := abs_norm_sub_norm_le A B
  have hsq : (‖A‖ - ‖B‖) ^ 2 ≤ ‖A - B‖ ^ 2 := by
    nlinarith [abs_nonneg (‖A‖ - ‖B‖), sq_abs (‖A‖ - ‖B‖), norm_nonneg (A - B)]
  rw [hA, hB, hAB] at hsq
  simpa only [rootReg, sub_sub_sub_cancel_right] using hsq

/-- Strong component convergence implies strong convergence of regularized roots. -/
theorem rootReg_eLpNorm_tendsto {ι : Type*} [Fintype ι] (ε : ℝ)
    {f : ℕ → ι → R3 → ℝ} {f₀ : ι → R3 → ℝ}
    (hf : ∀ n i, MemLp (f n i) 2 vol3) (hf₀ : ∀ i, MemLp (f₀ i) 2 vol3)
    (ht : ∀ i, Tendsto (fun n => eLpNorm (f n i - f₀ i) 2 vol3) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (rootReg ε (f n) - rootReg ε f₀) 2 vol3) atTop (𝓝 0) := by
  have hs := sum_eLpNorm_tendsto (v := fun i n x => ‖(f n i - f₀ i) x‖)
    (fun i => (ht i).congr (fun n => (eLpNorm_norm _ ((hf n i).sub (hf₀ i)).aestronglyMeasurable).symm))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => bot_le)
  intro n
  apply eLpNorm_mono_ae ((rootReg_memLp ε (hf n)).sub (rootReg_memLp ε hf₀)).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    change |rootReg ε (f n) x - rootReg ε f₀ x| ≤ ‖∑ i, ‖(f n i - f₀ i) x‖‖
    rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun i _ => norm_nonneg _))]
    have h := rootReg_sub_sq_le ε (f n) f₀ x
    have hsum := Finset.sum_sq_le_sq_sum_of_nonneg
      (fun i (_ : i ∈ Finset.univ) => norm_nonneg ((f n i - f₀ i) x))
    simp only [Real.norm_eq_abs, Pi.sub_apply, sq_abs] at hsum
    simp only [Real.norm_eq_abs, Pi.sub_apply]
    nlinarith [abs_nonneg (rootReg ε (f n) x - rootReg ε f₀ x),
      sq_abs (rootReg ε (f n) x - rootReg ε f₀ x),
      Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => abs_nonneg (f n i x - f₀ i x))]

/-- Measurability of the normalized finite-dimensional coefficients, including ε = 0. -/
theorem regularized_coeff_aestronglyMeasurable {ι : Type*} [Fintype ι] (ε : ℝ)
    {f : ι → R3 → ℝ} (hf : ∀ i, AEStronglyMeasurable (f i) vol3) (i : ι) :
    AEStronglyMeasurable (fun x => f i x / Real.sqrt (ε ^ 2 + ∑ j, f j x ^ 2)) vol3 :=
  ((hf i).aemeasurable.div (((aemeasurable_const (b := ε ^ 2)).add
    (Finset.aemeasurable_fun_sum Finset.univ fun j _ => (hf j).aemeasurable.pow_const 2)).sqrt)).aestronglyMeasurable

/-- The regularized coefficients are continuous under componentwise convergence when ε ≠ 0. -/
theorem regularized_coeff_tendsto {ι : Type*} [Fintype ι] {ε : ℝ} (hε : ε ≠ 0)
    {a : ℕ → ι → ℝ} {a₀ : ι → ℝ} (ht : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (a₀ i))) (i : ι) :
    Tendsto (fun n => a n i / Real.sqrt (ε ^ 2 + ∑ j, a n j ^ 2)) atTop
      (𝓝 (a₀ i / Real.sqrt (ε ^ 2 + ∑ j, a₀ j ^ 2))) := by
  have hs := tendsto_finsetSum Finset.univ (fun j _ => (ht j).pow 2)
  exact (ht i).div (tendsto_const_nhds.add hs).sqrt
    (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hε)
      (Finset.sum_nonneg (fun j _ => sq_nonneg (a₀ j))))).ne'

/-- Strong L² convergence and almost-everywhere component convergence pass to root gradients. -/
theorem rootGrad_eLpNorm_tendsto {ι : Type*} [Fintype ι] {ε : ℝ} (hε : ε ≠ 0)
    {f : ℕ → ι → R3 → ℝ} {f₀ : ι → R3 → ℝ}
    {G : ℕ → ι → R3 → R3} {G₀ : ι → R3 → R3}
    (hf : ∀ n i, AEStronglyMeasurable (f n i) vol3)
    (hf₀ : ∀ i, AEStronglyMeasurable (f₀ i) vol3)
    (hG : ∀ n i, MemLp (G n i) 2 vol3) (hG₀ : ∀ i, MemLp (G₀ i) 2 vol3)
    (hft : ∀ i, ∀ᵐ x ∂vol3, Tendsto (fun n => f n i x) atTop (𝓝 (f₀ i x)))
    (hGt : ∀ i, Tendsto (fun n => eLpNorm (G n i - G₀ i) 2 vol3) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (rootGrad ε (f n) (G n) - rootGrad ε f₀ G₀) 2 vol3)
      atTop (𝓝 0) := by
  have ht := sum_eLpNorm_tendsto (fun i => smul_varying_eLpNorm_tendsto
    (fun n => regularized_coeff_aestronglyMeasurable ε (hf n) i)
    (regularized_coeff_aestronglyMeasurable ε hf₀ i) (fun n => hG n i) (hG₀ i)
    (fun n => Eventually.of_forall fun x => abs_regularized_coeff_le_one ε (fun j => f n j x) i)
    (Eventually.of_forall fun x => abs_regularized_coeff_le_one ε (fun j => f₀ j x) i)
    ((ae_all_iff.mpr hft).mono fun x hx => regularized_coeff_tendsto hε hx i) (hGt i))
  convert ht using 1
  congr 1
  ext n
  congr 1
  ext x
  simp only [rootGrad, Pi.sub_apply, Finset.sum_sub_distrib]

/-- The regularized-root chain rule for finitely many real H¹ components. -/
theorem rootReg_isH1Gradient {ι : Type*} [Fintype ι] {ε : ℝ} (hε : ε ≠ 0)
    {f : ι → R3 → ℝ} {G : ι → R3 → R3} (hf : ∀ i, IsH1Gradient (f i) (G i)) :
    IsH1Gradient (rootReg ε f) (rootGrad ε f G) := by
  classical
  let b : ℕ → ContDiffBump (0 : R3) := fun n =>
    { rIn := (1 / ((n : ℝ) + 1)) / 2
      rOut := 1 / ((n : ℝ) + 1)
      rIn_pos := by positivity
      rIn_lt_rOut := by
        have h : 0 < 1 / ((n : ℝ) + 1) := by positivity
        linarith }
  have hbr : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hb1 : ∀ n, (b n).rOut ≤ 1 := fun n => by
    change 1 / ((n : ℝ) + 1) ≤ 1
    exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hb2 : ∀ᶠ n in atTop, (b n).rOut ≤ 2 * (b n).rIn :=
    Eventually.of_forall fun n => by dsimp [b]; linarith
  let F : ℕ → ι → R3 → ℝ := fun n i =>
    (b n).normed vol3 ⋆[ContinuousLinearMap.lsmul ℝ ℝ, vol3] f i
  let H : ℕ → ι → R3 → R3 := fun n i =>
    (b n).normed vol3 ⋆[ContinuousLinearMap.lsmul ℝ ℝ, vol3] G i
  have hF : ∀ n i, IsH1Gradient (F n i) (H n i) :=
    fun n i => mollify_isH1Gradient (hf i) (b n)
  have hFC : ∀ n i, ContDiff ℝ ∞ (F n i) := fun n i =>
    ((b n).hasCompactSupport_normed (μ := vol3)).contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (b n).contDiff_normed
      ((hf i).1.locallyIntegrable (by norm_num))
  have hgrad : ∀ n i x, gradient (F n i) x = H n i x :=
    fun n i x => gradient_mollify (hf i).1 (hf i).2.1 (hf i).2.2 (b n) x
  have hroot : ∀ n, IsH1Gradient (rootReg ε (F n)) (rootGrad ε (F n) (H n)) := by
    intro n
    have he : (fun i => gradient (F n i)) = H n := by
      funext i x
      exact hgrad n i x
    have hGL2 : ∀ i, MemLp (gradient (F n i)) 2 vol3 := by
      intro i
      simpa only [show gradient (F n i) = H n i from funext (hgrad n i)] using (hF n i).2.1
    simpa only [he] using rootReg_smooth_isH1Gradient hε (hFC n) (fun i => (hF n i).1) hGL2
  have hft : ∀ i, ∀ᵐ x ∂vol3, Tendsto (fun n => F n i x) atTop (𝓝 (f i x)) := fun i =>
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := vol3) hbr hb2
      ((hf i).1.locallyIntegrable (by norm_num))
  have hflim : ∀ i, Tendsto (fun n => eLpNorm (F n i - f i) 2 vol3) atTop (𝓝 0) := fun i =>
    mollify_L2_tendsto b hb1 hbr (hf i).1
  have hGlim : ∀ i, Tendsto (fun n => eLpNorm (H n i - G i) 2 vol3) atTop (𝓝 0) := fun i =>
    mollify_L2_tendsto b hb1 hbr (hf i).2.1
  refine ⟨rootReg_memLp ε (fun i => (hf i).1),
    rootGrad_memLp ε (fun i => (hf i).1.aestronglyMeasurable) (fun i => (hf i).2.1), ?_⟩
  exact weakGradient_of_eLpNorm_tendsto (fun n => (hroot n).1) (fun n => (hroot n).2.1)
    (rootReg_memLp ε (fun i => (hf i).1))
    (rootGrad_memLp ε (fun i => (hf i).1.aestronglyMeasurable) (fun i => (hf i).2.1))
    (fun n => (hroot n).2.2)
    (rootReg_eLpNorm_tendsto ε (fun n i => (hF n i).1) (fun i => (hf i).1) hflim)
    (rootGrad_eLpNorm_tendsto hε (fun n i => (hF n i).1.aestronglyMeasurable)
      (fun i => (hf i).1.aestronglyMeasurable) (fun n i => (hF n i).2.1)
      (fun i => (hf i).2.1) hft hGlim)

/-- The regularized root converges strongly in L² as ε tends to zero. -/
theorem rootReg_epsilon_tendsto {ι : Type*} [Fintype ι] {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) {f : ι → R3 → ℝ}
    (hf : ∀ i, MemLp (f i) 2 vol3) :
    Tendsto (fun n => eLpNorm (rootReg (ε n) f - rootReg 0 f) 2 vol3) atTop (𝓝 0) := by
  apply eLpNorm_tendsto_of_dominated
    (fun n => (rootReg_memLp (ε n) hf).sub (rootReg_memLp 0 hf))
    (rootReg_memLp 0 hf).integrable_sq
  · intro n
    exact Eventually.of_forall fun x => by
      have ha := rootReg_nonneg (ε n) f x
      have hb := rootReg_nonneg 0 f x
      have hh : rootReg (ε n) f x ≤ rootReg 0 f x := by
        simpa only [rootReg, zero_pow (by norm_num : 2 ≠ 0), zero_add, abs_zero, sub_zero]
          using rootReg_le_sqrt (ε n) f x
      change ‖rootReg (ε n) f x - rootReg 0 f x‖ ^ 2 ≤ rootReg 0 f x ^ 2
      rw [Real.norm_eq_abs, sq_abs]
      nlinarith
  · exact Eventually.of_forall fun x => by
      have h := (((hε.pow 2).add_const (∑ i, f i x ^ 2)).sqrt.sub hε.abs).sub_const (rootReg 0 f x)
      simpa [rootReg, Pi.sub_apply] using h

/-- The normalized coefficients converge at ε = 0, including points at which a component vanishes. -/
theorem regularized_coeff_epsilon_tendsto {ι : Type*} [Fintype ι] {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) (a : ι → ℝ) (i : ι) :
    Tendsto (fun n => a i / Real.sqrt (ε n ^ 2 + ∑ j, a j ^ 2)) atTop
      (𝓝 (a i / Real.sqrt (0 ^ 2 + ∑ j, a j ^ 2))) := by
  classical
  by_cases hi : a i = 0
  · simpa only [hi, zero_div] using (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop))
  · have hsum : a i ^ 2 ≤ ∑ j, a j ^ 2 :=
      Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => sq_nonneg (a j)) (Finset.mem_univ i)
    have hs : 0 < ∑ j, a j ^ 2 := lt_of_lt_of_le (sq_pos_of_ne_zero hi) hsum
    exact tendsto_const_nhds.div ((hε.pow 2).add_const _).sqrt
      (by simpa only [zero_pow (by norm_num : 2 ≠ 0), zero_add] using (Real.sqrt_pos.mpr hs).ne')

/-- The explicit root gradients converge strongly in L² as ε tends to zero. -/
theorem rootGrad_epsilon_tendsto {ι : Type*} [Fintype ι] {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) {f : ι → R3 → ℝ} {G : ι → R3 → R3}
    (hf : ∀ i, AEStronglyMeasurable (f i) vol3) (hG : ∀ i, MemLp (G i) 2 vol3) :
    Tendsto (fun n => eLpNorm (rootGrad (ε n) f G - rootGrad 0 f G) 2 vol3) atTop (𝓝 0) := by
  have ht : ∀ i, Tendsto (fun n => eLpNorm (fun x =>
      (f i x / Real.sqrt (ε n ^ 2 + ∑ j, f j x ^ 2) -
        f i x / Real.sqrt (0 ^ 2 + ∑ j, f j x ^ 2)) • G i x) 2 vol3) atTop (𝓝 0) := by
    intro i
    refine smul_fixed_eLpNorm_tendsto (C := 2)
      (fun n => (regularized_coeff_aestronglyMeasurable (ε n) hf i).sub
        (regularized_coeff_aestronglyMeasurable 0 hf i)) (hG i) ?_ ?_
    · intro n
      exact Eventually.of_forall fun x => by
        change |f i x / Real.sqrt (ε n ^ 2 + ∑ j, f j x ^ 2) -
          f i x / Real.sqrt (0 ^ 2 + ∑ j, f j x ^ 2)| ≤ 2
        have ha := abs_regularized_coeff_le_one (ε n) (fun j => f j x) i
        have hb := abs_regularized_coeff_le_one 0 (fun j => f j x) i
        exact (abs_sub _ _).trans (by linarith only [ha, hb])
    · exact Eventually.of_forall fun x => by
        let c : ℝ := f i x / Real.sqrt (0 ^ 2 + ∑ j, f j x ^ 2)
        have hc : Tendsto (fun n => f i x / Real.sqrt (ε n ^ 2 + ∑ j, f j x ^ 2))
            atTop (𝓝 c) := regularized_coeff_epsilon_tendsto hε (fun j => f j x) i
        have hh := hc.sub_const c
        rw [sub_self] at hh
        exact hh

  have hs := sum_eLpNorm_tendsto ht
  convert hs using 1
  congr 1
  ext n
  congr 1
  ext x
  simp only [rootGrad, Pi.sub_apply, Finset.sum_sub_distrib, sub_smul]

/-- The Euclidean norm of a finite family of real H¹ functions has the explicit weak gradient. -/
theorem finite_norm_isH1Gradient {ι : Type*} [Fintype ι]
    {f : ι → R3 → ℝ} {G : ι → R3 → R3} (hf : ∀ i, IsH1Gradient (f i) (G i)) :
    IsH1Gradient (fun x => Real.sqrt (∑ i, f i x ^ 2)) (rootGrad 0 f G) := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hε0 : ∀ n, ε n ≠ 0 := fun n => by dsimp [ε]; positivity
  have hroot : ∀ n, IsH1Gradient (rootReg (ε n) f) (rootGrad (ε n) f G) :=
    fun n => rootReg_isH1Gradient (hε0 n) hf
  have hh : IsH1Gradient (rootReg 0 f) (rootGrad 0 f G) := by
    refine ⟨rootReg_memLp 0 (fun i => (hf i).1),
      rootGrad_memLp 0 (fun i => (hf i).1.aestronglyMeasurable) (fun i => (hf i).2.1), ?_⟩
    exact weakGradient_of_eLpNorm_tendsto (fun n => (hroot n).1) (fun n => (hroot n).2.1)
      (rootReg_memLp 0 (fun i => (hf i).1))
      (rootGrad_memLp 0 (fun i => (hf i).1.aestronglyMeasurable) (fun i => (hf i).2.1))
      (fun n => (hroot n).2.2) (rootReg_epsilon_tendsto hε (fun i => (hf i).1))
      (rootGrad_epsilon_tendsto hε (fun i => (hf i).1.aestronglyMeasurable) (fun i => (hf i).2.1))
  have he : rootReg 0 f = fun x => Real.sqrt (∑ i, f i x ^ 2) := by
    funext x
    simp only [rootReg, zero_pow (by norm_num : 2 ≠ 0), zero_add, abs_zero, sub_zero]
  rwa [he] at hh

/-- Kato's contraction for the Euclidean norm of finitely many real H¹ components. -/
theorem finite_norm_contraction {ι : Type*} [Fintype ι]
    {f : ι → R3 → ℝ} {G : ι → R3 → R3} (hf : ∀ i, IsH1Gradient (f i) (G i)) :
    ∃ H : R3 → R3, IsH1Gradient (fun x => Real.sqrt (∑ i, f i x ^ 2)) H ∧
      (∀ x, ‖H x‖ ^ 2 ≤ ∑ i, ‖G i x‖ ^ 2) ∧
      (∫ x, ‖H x‖ ^ 2) ≤ ∑ i, ∫ x, ‖G i x‖ ^ 2 := by
  refine ⟨rootGrad 0 f G, finite_norm_isH1Gradient hf,
    fun x => regularized_gradient_bound 0 (fun i => f i x) (fun i => G i x), ?_⟩
  have hI : ∀ i, Integrable (fun x => ‖G i x‖ ^ 2) vol3 := fun i => (hf i).2.1.norm.integrable_sq
  rw [← integral_finsetSum _ (fun i _ => hI i)]
  apply integral_mono_ae (finite_norm_isH1Gradient hf).2.1.norm.integrable_sq
    (integrable_finsetSum _ (fun i _ => hI i))
  exact Eventually.of_forall fun x => regularized_gradient_bound 0 (fun i => f i x) (fun i => G i x)

end CoulombSystems.OneElectronH0
