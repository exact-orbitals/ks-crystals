import Common.Analysis.ProbeHydrogen
import Common.Analysis.BoundedCompact
import Common.Analysis.WeakGradConst
import Common.Analysis.TwoCentreOneElectronPartition

/-! # Shared analysis lemmas: TwoCentreOneElectron

Declarations used by more than one library. Their names keep the namespace in which
they were first stated. -/

open MeasureTheory Filter Topology Set Real
open scoped ContDiff ENNReal InnerProductSpace Convolution

noncomputable section

namespace TwoCentre.OneElectron

open RealAnalysis.C2WeakGradient RealAnalysis.H1 CoulombSystems
open CoulombSystems.ProbeHydrogen CoulombSystems.ProbeFree

/-- Translation of the classical gradient. -/
theorem gradient_add_right {f : R3 → ℝ} (hf : Differentiable ℝ f) (R x : R3) :
    gradient (fun y => f (y + R)) x = gradient f (x + R) := by
  have hd := (hf (x + R)).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const R)
  simp only [ContinuousLinearMap.comp_id] at hd
  change HasFDerivAt (fun y => f (y + R)) _ x at hd
  simp only [gradient, hd.fderiv]

/-- A smooth cutoff has a gradient given by the ordinary product rule. -/
theorem gradient_mul {f h : R3 → ℝ} (hf : Differentiable ℝ f)
    (hh : Differentiable ℝ h) (x : R3) :
    gradient (fun y => f y * h y) x = f x • gradient h x + h x • gradient f x := by
  apply ext_inner_right ℝ
  intro v
  simp only [inner_add_left, real_inner_smul_left, inner_gradient_left]
  rw [show (fun y => f y * h y) = f * h from rfl, fderiv_mul (hf x) (hh x)]
  rfl

/-- Fatou with a convergent real upper bound also proves integrability of the limit.
In particular the conclusion cannot be obtained from a junk-value Bochner integral. -/
theorem fatou_integrable {u : ℕ → R3 → ℝ} {f : R3 → ℝ} {B : ℕ → ℝ} {b : ℝ}
    (hi : ∀ n, Integrable (u n) vol3) (hn : ∀ n x, 0 ≤ u n x)
    (hf : ∀ᵐ x ∂vol3, Tendsto (fun n => u n x) atTop (𝓝 (f x)))
    (hb : ∀ n, (∫ x, u n x) ≤ B n) (hB : Tendsto B atTop (𝓝 b)) :
    Integrable f vol3 ∧ (∫ x, f x) ≤ b := by
  have hfm := aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hi n).1) hf
  have hfn : 0 ≤ᵐ[vol3] f := hf.mono fun x hx =>
    ge_of_tendsto' hx fun n => hn n x
  have he : (∫⁻ x, ENNReal.ofReal (f x) ∂vol3) ≤
      liminf (fun n => ∫⁻ x, ENNReal.ofReal (u n x) ∂vol3) atTop := by
    calc
      _ = ∫⁻ x, liminf (fun n => ENNReal.ofReal (u n x)) atTop ∂vol3 :=
        lintegral_congr_ae (hf.mono fun x hx => (ENNReal.tendsto_ofReal hx).liminf_eq.symm)
      _ ≤ _ := lintegral_liminf_le' fun n => (hi n).1.aemeasurable.ennreal_ofReal
  have hu : liminf (fun n => ∫⁻ x, ENNReal.ofReal (u n x) ∂vol3) atTop ≤
      ENNReal.ofReal b := by
    have hh := liminf_le_liminf (f := atTop) (Eventually.of_forall fun n => show
        (∫⁻ x, ENNReal.ofReal (u n x) ∂vol3) ≤ ENNReal.ofReal (B n) by
      rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (Eventually.of_forall (hn n))]
      exact ENNReal.ofReal_le_ofReal (hb n))
    simpa only [(ENNReal.tendsto_ofReal hB).liminf_eq] using hh
  have hfi : Integrable f vol3 := ⟨hfm,
    (hasFiniteIntegral_iff_ofReal hfn).mpr ((he.trans hu).trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hfi, ?_⟩
  have hb0 : 0 ≤ b := ge_of_tendsto' hB fun n =>
    (integral_nonneg (hn n)).trans (hb n)
  have hh := he.trans hu
  rw [← ofReal_integral_eq_lintegral_ofReal hfi hfn] at hh
  exact (ENNReal.ofReal_le_ofReal_iff hb0).mp hh

/-- The standard cutoffs tend to one locally, so their gradients eventually vanish. -/
theorem eventually_chiK_one (x : R3) :
    ∀ᶠ k in atTop, chiK k x = 1 ∧ gradient (chiK k) x = 0 := by
  filter_upwards [eventually_ge_atTop ⌈‖x‖ + 1⌉₊] with k hk
  have hx : ‖x‖ + 1 ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hk)
  have he : chiK k =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
    have hn := norm_le_norm_add_norm_sub' y x
    rw [Metric.mem_ball, dist_eq_norm] at hy
    exact chiK_eq_one (by linarith)
  refine ⟨chiK_eq_one (by linarith), ?_⟩
  rw [gradient, he.fderiv_eq]
  simp

/-- The cutoff products converge with their gradients and their squared norm integrals. -/
theorem cutoff_limits {f : R3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hm : MemLp f 2 vol3) (hg : MemLp (gradient f) 2 vol3) :
    Tendsto (fun k => ∫ x, (chiK k x * f x) ^ 2) atTop (𝓝 (∫ x, f x ^ 2)) ∧
    Tendsto (fun k => ∫ x, ‖gradient (fun y => chiK k y * f y) x‖ ^ 2) atTop
      (𝓝 (∫ x, ‖gradient f x‖ ^ 2)) := by
  have hf2 := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm
  have hg2 := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  obtain ⟨C, hC0, hC⟩ := exists_bound_fderiv_chiK
  have hpt : ∀ k x, ‖gradient (fun y => chiK k y * f y) x‖ ≤
      ‖gradient f x‖ + C * |f x| := by
    intro k x
    rw [gradient_mul ((contDiff_chiK k).differentiable (by simp))
      (hf.differentiable (by simp))]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (chiK_nonneg k x)]
    have h1 := mul_le_mul_of_nonneg_right (chiK_le_one k x) (norm_nonneg (gradient f x))
    have hck : ‖gradient (chiK k) x‖ ≤ C := by rw [norm_gradient_eq]; exact hC k x
    have h2 := mul_le_mul_of_nonneg_left hck (abs_nonneg (f x))
    linarith
  constructor
  · refine tendsto_integral_of_dominated_convergence (fun x => f x ^ 2)
      (fun k => (((contDiff_chiK k).continuous.mul hf.continuous).pow 2).aestronglyMeasurable)
      hf2 (fun k => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
      have hc := chiK_nonneg k x
      have hc1 := chiK_le_one k x
      nlinarith [sq_nonneg (f x), mul_nonneg (sq_nonneg (f x))
        (show 0 ≤ 1 - chiK k x ^ 2 by nlinarith)]
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_chiK_one x] with k hk
      simp [hk.1]
  · have hmajor : Integrable (fun x => 2 * ‖gradient f x‖ ^ 2 + 2 * C ^ 2 * f x ^ 2) vol3 :=
      (hg2.const_mul 2).add (hf2.const_mul (2 * C ^ 2))
    have hmeas : ∀ k, AEStronglyMeasurable
        (fun x => ‖gradient (fun y => chiK k y * f y) x‖ ^ 2) vol3 := by
      intro k
      have hcont : Continuous (gradient (fun y => chiK k y * f y)) :=
        (InnerProductSpace.toDual ℝ R3).symm.continuous.comp
          (((contDiff_chiK k).mul hf).continuous_fderiv (by simp))
      exact (hcont.norm.pow 2).aestronglyMeasurable
    refine tendsto_integral_of_dominated_convergence
      (fun x => 2 * ‖gradient f x‖ ^ 2 + 2 * C ^ 2 * f x ^ 2)
      hmeas hmajor (fun k => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hs := pow_le_pow_left₀ (norm_nonneg _) (hpt k x) 2
      nlinarith [sq_nonneg (‖gradient f x‖ - C * |f x|), sq_abs (f x)]
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_chiK_one x] with k hk
      simp only [gradient_mul ((contDiff_chiK k).differentiable (by simp))
        (hf.differentiable (by simp)), hk.1, hk.2, one_smul, smul_zero, add_zero]

/-- Transfer a nonnegative potential estimate from the test core to smooth H¹ functions. -/
theorem form_bound_smooth {w : R3 → ℝ} (hw : ∀ x, 0 ≤ w x) {A B : ℝ}
    (hcore : ∀ ζ ∈ testFns univ, Integrable (fun x => w x * ζ x ^ 2) vol3 ∧
      (∫ x, w x * ζ x ^ 2) ≤ A * (∫ x, ‖gradient ζ x‖ ^ 2) + B * (∫ x, ζ x ^ 2))
    {f : R3 → ℝ} (hf : ContDiff ℝ ∞ f) (hm : MemLp f 2 vol3)
    (hg : MemLp (gradient f) 2 vol3) :
    Integrable (fun x => w x * f x ^ 2) vol3 ∧
      (∫ x, w x * f x ^ 2) ≤ A * (∫ x, ‖gradient f x‖ ^ 2) + B * (∫ x, f x ^ 2) := by
  have hc : ∀ k, (fun x => chiK k x * f x) ∈ testFns univ := fun k =>
    ⟨(contDiff_chiK k).mul hf, (hasCompactSupport_chiK k).mul_right, subset_univ _⟩
  have hl := cutoff_limits hf hm hg
  exact fatou_integrable (fun k => (hcore _ (hc k)).1)
    (fun k x => mul_nonneg (hw x) (sq_nonneg _))
    (Eventually.of_forall fun x => show Tendsto
      (fun k => w x * (chiK k x * f x) ^ 2) atTop (𝓝 (w x * f x ^ 2)) by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_chiK_one x] with k hk
      simp [hk.1])
    (fun k => (hcore _ (hc k)).2) ((hl.2.const_mul A).add (hl.1.const_mul B))

/-- Transfer a nonnegative potential estimate from the test core to the weak-gradient H¹
space. The only assumed bound is on smooth compactly supported tests. -/
theorem form_bound_h1 {w : R3 → ℝ} (hw : ∀ x, 0 ≤ w x) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hcore : ∀ ζ ∈ testFns univ, Integrable (fun x => w x * ζ x ^ 2) vol3 ∧
      (∫ x, w x * ζ x ^ 2) ≤ A * (∫ x, ‖gradient ζ x‖ ^ 2) + B * (∫ x, ζ x ^ 2))
    {f : R3 → ℝ} {g : R3 → R3} (h : IsH1Gradient f g) :
    Integrable (fun x => w x * f x ^ 2) vol3 ∧
      (∫ x, w x * f x ^ 2) ≤ A * (∫ x, ‖g x‖ ^ 2) + B * (∫ x, f x ^ 2) := by
  obtain ⟨b, hr, hbr⟩ := CoulombSystems.exists_bump_seq
  let u : ℕ → R3 → ℝ := fun k => f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, vol3] (b k).normed vol3
  have hu : ∀ k, ContDiff ℝ ∞ (u k) := fun k =>
    (b k).hasCompactSupport_normed.contDiff_convolution_right
      (ContinuousLinearMap.lsmul ℝ ℝ) (h.1.locallyIntegrable (by norm_num)) (b k).contDiff_normed
  have he : ∀ k, u k = (b k).normed vol3 ⋆[ContinuousLinearMap.lsmul ℝ ℝ, vol3] f := by
    intro k
    ext x
    dsimp only [u]
    rw [convolution_lsmul_swap]
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_comm]
  have hgrad : ∀ k, gradient (u k) =
      (b k).normed vol3 ⋆[ContinuousLinearMap.lsmul ℝ ℝ, vol3] g := fun k =>
    CoulombSystems.BoundedCompact.gradient_convolution
      (h.1.locallyIntegrable (by norm_num)) (h.2.1.locallyIntegrable (by norm_num)) h.2.2
      (b k).contDiff_normed (b k).hasCompactSupport_normed
  have hm := fun k => CoulombSystems.BoundedCompact.integral_norm_convolution_sq_le h.1 (b k)
  have hg := fun k => CoulombSystems.BoundedCompact.integral_norm_convolution_sq_le h.2.1 (b k)
  have hs : ∀ k, Integrable (fun x => w x * u k x ^ 2) vol3 ∧
      (∫ x, w x * u k x ^ 2) ≤ A * (∫ x, ‖g x‖ ^ 2) + B * (∫ x, f x ^ 2) := by
    intro k
    have hmk : MemLp (u k) 2 vol3 := by rw [he k]; exact (hm k).1
    have hgk : MemLp (gradient (u k)) 2 vol3 := by rw [hgrad k]; exact (hg k).1
    obtain ⟨hi, hb⟩ := form_bound_smooth hw hcore (hu k) hmk hgk
    refine ⟨hi, hb.trans ?_⟩
    have hn := (hm k).2
    have hgn := (hg k).2
    rw [← he k] at hn
    rw [← hgrad k] at hgn
    simp only [Real.norm_eq_abs, sq_abs] at hn
    exact add_le_add (mul_le_mul_of_nonneg_left hgn hA) (mul_le_mul_of_nonneg_left hn hB)
  have hl := CoulombSystems.ae_tendsto_bump_conv hr hbr (h.1.locallyIntegrable (by norm_num))
  simp_rw [← he] at hl
  exact fatou_integrable (fun k => (hs k).1) (fun k x => mul_nonneg (hw x) (sq_nonneg _))
    (hl.mono fun x hx => (hx.pow 2).const_mul (w x)) (fun k => (hs k).2)
    tendsto_const_nhds

open TwoCentre.OneElectronPartition

end TwoCentre.OneElectron
