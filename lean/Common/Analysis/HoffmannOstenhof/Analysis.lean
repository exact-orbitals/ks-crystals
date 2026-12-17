import Common.Analysis.BoundedCompact
import Common.Analysis.WeakGradConst

/-! # Shared analysis lemmas: HoffmannOstenhof.Analysis

Declarations used by more than one library. Their names keep the namespace in which
they were first stated. -/

open MeasureTheory Filter Set Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace ContDiff Convolution

noncomputable section

namespace CoulombSystems.HoffmannOstenhof

open RealAnalysis.C2WeakGradient RealAnalysis.H1

/-- Weak sequential compactness in a separable real Hilbert space, with the
original closed-ball bound. This is used for the regularized gradients. -/
theorem hilbert_weak_subseq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    {u : ℕ → E} {C : ℝ} (hC : ∀ n, ‖u n‖ ≤ C) :
    ∃ (g : E) (φ : ℕ → ℕ), ‖g‖ ≤ C ∧ StrictMono φ ∧
      ∀ h : E, Tendsto (fun n => ⟪u (φ n), h⟫_ℝ) atTop (𝓝 ⟪g, h⟫_ℝ) := by
  let Λ : ℕ → WeakDual ℝ E := fun n =>
    WeakDual.toStrongDual.symm (InnerProductSpace.toDual ℝ E (u n))
  have hΛ : ∀ n, Λ n ∈ WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℝ E) C := by
    intro n
    change dist (InnerProductSpace.toDual ℝ E (u n)) 0 ≤ C
    simpa only [dist_zero_right, (InnerProductSpace.toDual ℝ E).norm_map] using hC n
  obtain ⟨L, hL, φ, hφ, hlim⟩ := WeakDual.isSeqCompact_closedBall ℝ E 0 C hΛ
  let g : E := (InnerProductSpace.toDual ℝ E).symm (WeakDual.toStrongDual L)
  have hg : ‖g‖ ≤ C := by
    change ‖(InnerProductSpace.toDual ℝ E).symm (WeakDual.toStrongDual L)‖ ≤ C
    rw [(InnerProductSpace.toDual ℝ E).symm.norm_map]
    change dist (WeakDual.toStrongDual L) 0 ≤ C at hL
    simpa only [dist_zero_right] using hL
  refine ⟨g, φ, hg, hφ, ?_⟩
  intro h
  have ht := ((WeakDual.eval_continuous h).tendsto L).comp hlim
  change Tendsto (fun n => (InnerProductSpace.toDual ℝ E (u (φ n))) h) atTop
    (𝓝 ((WeakDual.toStrongDual L) h)) at ht
  simpa only [InnerProductSpace.toDual_apply_apply, g,
    InnerProductSpace.toDual_symm_apply] using ht

private theorem inner_toLp_eq_integral
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : α → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ x, ⟪f x, g x⟫_ℝ ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy]

/-- Integrating the pointwise Fisher-information bound against a nonnegative
weight preserves its quadratic form. This supplies Cauchy–Schwarz both for
the marginal and for its normalized-kernel mollification. -/
theorem weighted_fisher_bound
    {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w ρ J : α → ℝ} {g : α → E}
    (hw : ∀ x, 0 ≤ w x) (hρ : ∀ x, 0 ≤ ρ x) (hJ : ∀ x, 0 ≤ J x)
    (hρw : Integrable (fun x => w x * ρ x) μ)
    (hJw : Integrable (fun x => w x * J x) μ)
    (hgw : Integrable (fun x => w x • g x) μ)
    (hpoint : ∀ᵐ x ∂μ, ‖g x‖ ^ 2 ≤ 4 * ρ x * J x) :
    ‖∫ x, w x • g x ∂μ‖ ^ 2 ≤
      4 * (∫ x, w x * ρ x ∂μ) * (∫ x, w x * J x ∂μ) := by
  let a : α → ℝ := fun x => Real.sqrt (w x * ρ x)
  let b : α → ℝ := fun x => Real.sqrt (w x * J x)
  have ha2 (x : α) : a x ^ 2 = w x * ρ x := Real.sq_sqrt (mul_nonneg (hw x) (hρ x))
  have hb2 (x : α) : b x ^ 2 = w x * J x := Real.sq_sqrt (mul_nonneg (hw x) (hJ x))
  have ham : AEStronglyMeasurable a μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hρw.aestronglyMeasurable
  have hbm : AEStronglyMeasurable b μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hJw.aestronglyMeasurable
  have ha : MemLp a 2 μ := (memLp_two_iff_integrable_sq ham).mpr (by simpa only [ha2] using hρw)
  have hb : MemLp b 2 μ := (memLp_two_iff_integrable_sq hbm).mpr (by simpa only [hb2] using hJw)
  have hnorm : ∀ᵐ x ∂μ, ‖w x • g x‖ ≤ 2 * (a x * b x) := hpoint.mono fun x hx => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw x)]
    apply (sq_le_sq₀ (mul_nonneg (hw x) (norm_nonneg _))
      (mul_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))).mp
    calc
      (w x * ‖g x‖) ^ 2 = w x ^ 2 * ‖g x‖ ^ 2 := mul_pow _ _ _
      _ ≤ w x ^ 2 * (4 * ρ x * J x) := mul_le_mul_of_nonneg_left hx (sq_nonneg _)
      _ = (2 * (a x * b x)) ^ 2 := by rw [mul_pow, mul_pow, ha2, hb2]; ring
  have hab : Integrable (fun x => a x * b x) μ := ha.integrable_mul hb
  have hbound : ‖∫ x, w x • g x ∂μ‖ ≤ 2 * ∫ x, a x * b x ∂μ := by
    calc
      _ ≤ ∫ x, ‖w x • g x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, 2 * (a x * b x) ∂μ := integral_mono_ae hgw.norm (hab.const_mul 2) hnorm
      _ = _ := integral_const_mul _ _
  have hinner : (∫ x, a x * b x ∂μ) = ⟪ha.toLp a, hb.toLp b⟫_ℝ := by
    simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using (inner_toLp_eq_integral ha hb).symm
  have hCS : (∫ x, a x * b x ∂μ) ≤ ‖ha.toLp a‖ * ‖hb.toLp b‖ := by
    rw [hinner]
    exact real_inner_le_norm _ _
  have hfinal := hbound.trans (mul_le_mul_of_nonneg_left hCS (by norm_num : (0 : ℝ) ≤ 2))
  have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2 * (‖ha.toLp a‖ * ‖hb.toLp b‖))).mpr hfinal
  have hna : ‖ha.toLp a‖ ^ 2 = ∫ x, w x * ρ x ∂μ := by
    rw [← real_inner_self_eq_norm_sq, inner_toLp_eq_integral]
    simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, ha2]
  have hnb : ‖hb.toLp b‖ ^ 2 = ∫ x, w x * J x ∂μ := by
    rw [← real_inner_self_eq_norm_sq, inner_toLp_eq_integral]
    simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, hb2]
  convert hs using 1
  rw [mul_pow, mul_pow, hna, hnb]
  ring

/-- Weak lower semicontinuity for the square-root approximation argument:
strong `L²` convergence of functions and a uniform gradient energy bound
produce an `H¹` limit with the same bound. No convergence of gradients is
assumed; their weakly convergent subsequence is constructed above. -/
theorem h1_limit_of_gradient_bound
    {f : ℕ → R3 → ℝ} {g : ℕ → R3 → R3} {u : R3 → ℝ} {C : ℝ}
    (h : ∀ n, IsH1Gradient (f n) (g n)) (hu : MemLp u 2 vol3)
    (hlim : Tendsto (fun n => (h n).1.toLp (f n)) atTop (𝓝 (hu.toLp u)))
    (hC : 0 ≤ C) (hbound : ∀ n, (∫ x, ‖g n x‖ ^ 2) ≤ C) :
    ∃ G : R3 → R3, IsH1Gradient u G ∧ (∫ x, ‖G x‖ ^ 2) ≤ C := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let V : ℕ → Lp R3 2 vol3 := fun n => (h n).2.1.toLp (g n)
  have hV : ∀ n, ‖V n‖ ≤ Real.sqrt C := by
    intro n
    apply (Real.le_sqrt (norm_nonneg _) hC).mpr
    exact (ProbeFree.integral_norm_sq_eq_norm_toLp (h n).2.1).symm.le.trans (hbound n)
  obtain ⟨G, φ, hG, hφ, hw⟩ := hilbert_weak_subseq hV
  have hweak : HasWeakGradient u (G : R3 → R3) := by
    intro ζ hζ hcs v
    let d : R3 → ℝ := fun x => fderiv ℝ ζ x v
    have hd : MemLp d 2 vol3 :=
      ((hζ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous.memLp_of_hasCompactSupport
        (hcs.fderiv_apply ℝ v)
    let t : R3 → R3 := fun x => ζ x • v
    have ht : MemLp t 2 vol3 :=
      (hζ.continuous.smul continuous_const).memLp_of_hasCompactSupport
        (hcs.comp_left (g := fun c : ℝ => c • v) (zero_smul ℝ v))
    have hleft : Tendsto (fun n => ∫ x, f (φ n) x * d x) atTop
        (𝓝 (∫ x, u x * d x)) := by
      have hl := (hlim.comp hφ.tendsto_atTop).inner
        (tendsto_const_nhds (x := hd.toLp d)) (𝕜 := ℝ)
      simpa only [Function.comp_apply, inner_toLp_eq_integral,
        RCLike.inner_apply, conj_trivial, mul_comm] using hl
    have hright : Tendsto (fun n => ∫ x, ⟪g (φ n) x, v⟫_ℝ * ζ x) atTop
        (𝓝 (∫ x, ⟪G x, v⟫_ℝ * ζ x)) := by
      have hr := hw (ht.toLp t)
      have hseq (n : ℕ) : ⟪V n, ht.toLp t⟫_ℝ = ∫ x, ⟪g n x, v⟫_ℝ * ζ x := by
        rw [inner_toLp_eq_integral]
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by simp only [t, real_inner_smul_right, mul_comm]
      have hlast : ⟪G, ht.toLp t⟫_ℝ = ∫ x, ⟪G x, v⟫_ℝ * ζ x := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [ht.coeFn_toLp] with x hx
        simp only [hx, t, real_inner_smul_right, mul_comm]
      simpa only [hseq, hlast] using hr
    apply tendsto_nhds_unique hleft
    exact hright.neg.congr fun n => ((h (φ n)).2.2 ζ hζ hcs v).symm
  refine ⟨G, ⟨hu, Lp.memLp G, hweak⟩, ?_⟩
  rw [ProbeFree.integral_norm_sq_eq_norm_toLp (Lp.memLp G), Lp.toLp_coeFn]
  exact ((sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg C)).mpr hG).trans_eq (Real.sq_sqrt hC)

end CoulombSystems.HoffmannOstenhof
