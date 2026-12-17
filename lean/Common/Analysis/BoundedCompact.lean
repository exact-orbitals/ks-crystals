import Common.Analysis.ProbeFree
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! # Shared analysis lemmas: BoundedCompact

Declarations used by more than one library. Their names keep the namespace in which
they were first stated. -/

open MeasureTheory Filter Set Topology ContinuousLinearMap
open scoped ContDiff Convolution InnerProductSpace ENNReal Pointwise

noncomputable section

namespace CoulombSystems.BoundedCompact

open RealAnalysis.C2WeakGradient RealAnalysis.H1

/-- Convolution transfers a locally integrable weak gradient to the classical gradient.
The integrability hypotheses make both distributional test pairings honest integrals. -/
theorem gradient_convolution {f : R3 → ℝ} {g : R3 → R3}
    (hf : LocallyIntegrable f vol3) (hg : LocallyIntegrable g vol3)
    (hw : HasWeakGradient f g) {η : R3 → ℝ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) :
    gradient (f ⋆[lsmul ℝ ℝ, vol3] η) = η ⋆[lsmul ℝ ℝ, vol3] g := by
  funext x
  apply ext_inner_right ℝ
  intro v
  have hd := hηc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hf
    (hη.of_le (by simp)) x
  have hp : ContDiff ℝ ∞ (fun y : R3 => η (x - y)) :=
    hη.comp (contDiff_const.sub contDiff_id)
  have hc : HasCompactSupport (fun y : R3 => η (x - y)) :=
    hηc.comp_homeomorph ((Homeomorph.neg R3).trans (Homeomorph.addLeft x))
  have hder : ∀ y, fderiv ℝ (fun y : R3 => η (x - y)) y v =
      -(fderiv ℝ η (x - y) v) := by
    intro y
    have h := ((hη.differentiable (by simp)) (x - y)).hasFDerivAt.comp y
      ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
    change HasFDerivAt (fun y : R3 => η (x - y)) _ y at h
    rw [h.fderiv]
    simp
  have ht := hw (fun y => η (x - y)) hp hc v
  simp only [hder, mul_neg, integral_neg] at ht
  have hi := hηc.convolutionExists_right (lsmul ℝ ℝ).flip hg hη.continuous x
  change Integrable (fun y => η (x - y) • g y) vol3 at hi
  rw [convolution_eq_swap]
  change ⟪gradient (f ⋆[lsmul ℝ ℝ, vol3] η) x, v⟫_ℝ =
    ⟪∫ y, η (x - y) • g y, v⟫_ℝ
  rw [inner_gradient_left, hd.fderiv,
    convolution_precompR_apply (lsmul ℝ ℝ) hf (hηc.fderiv ℝ)
      (hη.continuous_fderiv (by simp)), convolution_def]
  have hI := integral_inner (𝕜 := ℝ) hi v
  have hI' : (∫ y, ⟪g y, v⟫_ℝ * η (x - y)) =
      ⟪∫ y, η (x - y) • g y, v⟫_ℝ := by
    simpa only [inner_smul_right, real_inner_comm, mul_comm] using hI
  simpa only [lsmul_apply, smul_eq_mul] using (neg_injective ht).trans hI'

/-- Small convolutions stay inside a prescribed open neighborhood of the compact support. -/
theorem convolution_mem_testFns {f : R3 → ℝ} (hf : LocallyIntegrable f vol3)
    (hfc : HasCompactSupport f) {U : Set R3} (hU : IsOpen U)
    (hfU : tsupport f ⊆ U) :
    ∃ δ > (0 : ℝ), ∀ b : ContDiffBump (0 : R3), b.rOut ≤ δ →
      (f ⋆[lsmul ℝ ℝ, vol3] b.normed vol3) ∈ testFns U := by
  obtain ⟨δ, hδ, hδU⟩ := hfc.exists_cthickening_subset_open hU hfU
  refine ⟨δ, hδ, fun b hb => ⟨?_, hfc.convolution (lsmul ℝ ℝ) b.hasCompactSupport_normed, ?_⟩⟩
  · exact b.hasCompactSupport_normed.contDiff_convolution_right (lsmul ℝ ℝ) hf
      b.contDiff_normed
  · apply Subset.trans _ hδU
    apply closure_minimal _ Metric.isClosed_cthickening
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := support_convolution_subset (lsmul ℝ ℝ) hx
    have hzδ : ‖z‖ ≤ δ := by
      rw [b.support_normed_eq] at hz
      exact (show ‖z‖ < b.rOut by simpa [Metric.mem_ball] using hz).le.trans hb
    exact Metric.mem_cthickening_of_dist_le (y + z) y δ (tsupport f) (subset_closure hy)
      (by simpa using hzδ)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem weighted_sq_integral_le {w : R3 → ℝ} {g : R3 → E} {c : E}
    (hw : Integrable w vol3) (hw1 : (∫ y, w y) = 1) (hwn : ∀ y, 0 ≤ w y)
    (hi : Integrable (fun y => w y • g y) vol3)
    (his : Integrable (fun y => w y * ‖g y‖ ^ 2) vol3)
    (hc : (∫ y, w y • g y) = c) : ‖c‖ ^ 2 ≤ ∫ y, w y * ‖g y‖ ^ 2 := by
  have hinner : ∫ y, ⟪w y • g y, c⟫_ℝ = ‖c‖ ^ 2 := by
    have h := integral_inner (𝕜 := ℝ) hi c
    rw [hc, real_inner_self_eq_norm_sq] at h
    simpa only [real_inner_comm] using h
  have hpt : ∀ y, w y * ‖g y - c‖ ^ 2 =
      (w y * ‖g y‖ ^ 2 - 2 * ⟪w y • g y, c⟫_ℝ) + w y * ‖c‖ ^ 2 := by
    intro y
    rw [norm_sub_sq_real, real_inner_smul_left]
    ring
  have heq : (∫ y, w y * ‖g y - c‖ ^ 2) = (∫ y, w y * ‖g y‖ ^ 2) - ‖c‖ ^ 2 := by
    have hcross : Integrable (fun y => 2 * ⟪w y • g y, c⟫_ℝ) vol3 :=
      (hi.inner_const (𝕜 := ℝ) c).const_mul 2
    have hconst : Integrable (fun y => w y * ‖c‖ ^ 2) vol3 := hw.mul_const (‖c‖ ^ 2)
    have hsubint : Integrable (fun y => w y * ‖g y‖ ^ 2 - 2 * ⟪w y • g y, c⟫_ℝ) vol3 :=
      his.sub hcross
    simp only [hpt]
    calc
      _ = ((∫ y, w y * ‖g y‖ ^ 2) - 2 * ∫ y, ⟪w y • g y, c⟫_ℝ) +
          (∫ y, w y) * ‖c‖ ^ 2 := by
        calc
          _ = (∫ y, w y * ‖g y‖ ^ 2 - 2 * ⟪w y • g y, c⟫_ℝ) +
              ∫ y, w y * ‖c‖ ^ 2 :=
            integral_add hsubint hconst
          _ = _ := by
            have hsub := integral_sub his hcross
            change (∫ y, w y * ‖g y‖ ^ 2 - 2 * ⟪w y • g y, c⟫_ℝ) = _ at hsub
            rw [hsub, integral_const_mul, integral_mul_const]
      _ = _ := by rw [hinner, hw1]; ring
  have hn : 0 ≤ ∫ y, w y * ‖g y - c‖ ^ 2 :=
    integral_nonneg fun y => mul_nonneg (hwn y) (sq_nonneg _)
  linarith

/-- Jensen's quadratic inequality for convolution by a normalized bump. -/
theorem norm_convolution_sq_le {g : R3 → E} (hg : MemLp g 2 vol3)
    (b : ContDiffBump (0 : R3)) (x : R3) :
    ‖(b.normed vol3 ⋆[lsmul ℝ ℝ, vol3] g) x‖ ^ 2 ≤
      (b.normed vol3 ⋆[lsmul ℝ ℝ, vol3] (fun y => ‖g y‖ ^ 2)) x := by
  let c : E := (b.normed vol3 ⋆[lsmul ℝ ℝ, vol3] g) x
  let w : R3 → ℝ := fun y => b.normed vol3 (x - y)
  have hw : Integrable w vol3 := b.integrable_normed.comp_sub_left x
  have hw1 : ∫ y, w y = 1 := by
    dsimp [w]
    rw [integral_sub_left_eq_self, b.integral_normed]
  have hi : Integrable (fun y => w y • g y) vol3 :=
    b.hasCompactSupport_normed.convolutionExists_right (lsmul ℝ ℝ).flip
      (hg.locallyIntegrable (by norm_num)) b.continuous_normed x
  have hs := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have his : Integrable (fun y => w y * ‖g y‖ ^ 2) vol3 :=
    b.hasCompactSupport_normed.convolutionExists_right (lsmul ℝ ℝ).flip
      hs.locallyIntegrable b.continuous_normed x
  have hc : ∫ y, w y • g y = c := by
    dsimp [c, w]
    rw [convolution_eq_swap]
    rfl
  have hbound := weighted_sq_integral_le hw hw1 (fun y => b.nonneg_normed _) hi his hc
  change ‖c‖ ^ 2 ≤ _
  conv_rhs => rw [convolution_eq_swap]
  exact hbound

/-- Convolution by a normalized bump is a contraction for the squared `L²` norm. -/
theorem integral_norm_convolution_sq_le {g : R3 → E} (hg : MemLp g 2 vol3)
    (b : ContDiffBump (0 : R3)) :
    MemLp (b.normed vol3 ⋆[lsmul ℝ ℝ, vol3] g) 2 vol3 ∧
      (∫ x, ‖(b.normed vol3 ⋆[lsmul ℝ ℝ, vol3] g) x‖ ^ 2) ≤ ∫ x, ‖g x‖ ^ 2 := by
  have hs := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hm : Continuous (b.normed vol3 ⋆[lsmul ℝ ℝ, vol3] g) :=
    b.hasCompactSupport_normed.continuous_convolution_left (lsmul ℝ ℝ)
      b.continuous_normed (hg.locallyIntegrable (by norm_num))
  have he : Integrable (b.normed vol3 ⋆[lsmul ℝ ℝ, vol3] (fun y => ‖g y‖ ^ 2)) vol3 :=
    b.integrable_normed.integrable_convolution (lsmul ℝ ℝ) hs
  have hi : Integrable (fun x => ‖(b.normed vol3 ⋆[lsmul ℝ ℝ, vol3] g) x‖ ^ 2) vol3 := by
    refine he.mono' (hm.norm.pow 2).aestronglyMeasurable ?_
    filter_upwards with x
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using norm_convolution_sq_le hg b x
  refine ⟨(memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr hi, ?_⟩
  calc
    (∫ x, ‖(b.normed vol3 ⋆[lsmul ℝ ℝ, vol3] g) x‖ ^ 2) ≤
        ∫ x, (b.normed vol3 ⋆[lsmul ℝ ℝ, vol3] (fun y => ‖g y‖ ^ 2)) x :=
      integral_mono hi he (norm_convolution_sq_le hg b)
    _ = ∫ x, ‖g x‖ ^ 2 := by
      rw [integral_convolution (lsmul ℝ ℝ) b.integrable_normed hs, b.integral_normed]
      simp

/-- In a real Hilbert-valued `L²` space, a.e. convergence and an upper bound by the
limit's norm imply strong convergence. The proof uses Fatou and the parallelogram identity. -/
theorem l2_tendsto_of_ae_of_bound {u : ℕ → R3 → E} {g : R3 → E}
    (hu : ∀ n, MemLp (u n) 2 vol3) (hg : MemLp g 2 vol3)
    (hb : ∀ n, eLpNorm (u n) 2 vol3 ≤ eLpNorm g 2 vol3)
    (ha : ∀ᵐ x ∂vol3, Tendsto (fun n => u n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => eLpNorm (u n - g) 2 vol3) atTop (𝓝 0) := by
  have he : eLpNorm (g + g) 2 vol3 = eLpNorm g 2 vol3 + eLpNorm g 2 vol3 := by
    rw [← two_smul ℝ g, eLpNorm_const_smul]
    rw [Real.eNorm_eq_ofReal (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [two_mul]
  have hfatou := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := (2 : ℝ≥0∞))
    (fun n => (hu n).aestronglyMeasurable.add hg.aestronglyMeasurable)
    (g + g) (hg.add hg).aestronglyMeasurable
    (ha.mono fun x hx => hx.add_const (g x))
  have hupper : ∀ n, eLpNorm (u n + g) 2 vol3 ≤ eLpNorm (g + g) 2 vol3 := by
    intro n
    rw [he]
    exact (eLpNorm_add_le (by norm_num)).trans (add_le_add (hb n) le_rfl)
  have hsum := tendsto_of_le_liminf_of_limsup_le hfatou
    (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall hupper))
  have hreal := (ENNReal.tendsto_toReal (hg.add hg).eLpNorm_ne_top).comp hsum
  let G := hg.toLp g
  let U := fun n => (hu n).toLp (u n)
  have hnorm : Tendsto (fun n => ‖U n + G‖) atTop (𝓝 (2 * ‖G‖)) := by
    have heq : ∀ n, (eLpNorm (u n + g) 2 vol3).toReal = ‖U n + G‖ := by
      intro n
      rw [← Lp.norm_toLp (u n + g) ((hu n).add hg), MemLp.toLp_add (hu n) hg]
    simp only [Function.comp_def, heq] at hreal
    have hdouble : ‖hg.toLp g + hg.toLp g‖ = 2 * ‖hg.toLp g‖ := by
      rw [← two_smul ℝ (hg.toLp g), norm_smul]
      norm_num
    rw [← Lp.norm_toLp (g + g) (hg.add hg), MemLp.toLp_add hg hg, hdouble] at hreal
    exact hreal
  have hbn : ∀ n, ‖U n‖ ≤ ‖G‖ := by
    intro n
    dsimp [U, G]
    simp only [Lp.norm_toLp]
    exact ENNReal.toReal_mono hg.eLpNorm_ne_top (hb n)
  have hsq : Tendsto (fun n => ‖U n - G‖ ^ 2) atTop (𝓝 0) := by
    have htop : Tendsto (fun n => 4 * ‖G‖ ^ 2 - ‖U n + G‖ ^ 2) atTop (𝓝 0) := by
      convert (tendsto_const_nhds (x := 4 * ‖G‖ ^ 2)).sub (hnorm.pow 2) using 1 <;> ring
    apply squeeze_zero (fun n => sq_nonneg _) (fun n => ?_) htop
    have hp := parallelogram_law_with_norm ℝ (U n) G
    have hbn' := sq_le_sq₀ (norm_nonneg (U n)) (norm_nonneg G) |>.mpr (hbn n)
    linarith
  have hn : Tendsto (fun n => ‖U n - G‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  apply (ENNReal.tendsto_toReal_iff (fun n => ((hu n).sub hg).eLpNorm_ne_top)
    ENNReal.zero_ne_top).mp
  simpa only [G, U, ← MemLp.toLp_sub, Lp.norm_toLp, ENNReal.toReal_zero] using hn

/-- Strong `L²` convergence of normalized bump convolutions, including weak-gradient fields. -/
theorem convolution_tendsto_l2 {g : R3 → E} (hg : MemLp g 2 vol3)
    {b : ℕ → ContDiffBump (0 : R3)}
    (hr : Tendsto (fun n => (b n).rOut) atTop (𝓝 0))
    (hbr : ∀ᶠ n in atTop, (b n).rOut ≤ 2 * (b n).rIn) :
    Tendsto (fun n => eLpNorm ((b n).normed vol3 ⋆[lsmul ℝ ℝ, vol3] g - g) 2 vol3)
      atTop (𝓝 0) := by
  have hi := fun n => integral_norm_convolution_sq_le hg (b n)
  apply l2_tendsto_of_ae_of_bound (fun n => (hi n).1) hg
  · intro n
    apply (ENNReal.toReal_le_toReal (hi n).1.eLpNorm_ne_top hg.eLpNorm_ne_top).mp
    rw [← Lp.norm_toLp _ (hi n).1, ← Lp.norm_toLp g hg]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact (ProbeFree.integral_norm_sq_eq_norm_toLp (hi n).1).symm.le.trans
      ((hi n).2.trans (ProbeFree.integral_norm_sq_eq_norm_toLp hg).le)
  · exact ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hr hbr
      (hg.locallyIntegrable (by norm_num))

end CoulombSystems.BoundedCompact
