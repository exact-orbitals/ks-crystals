import ThermalCrystals.CoulombHardy
import ThermalCrystals.Ground.TaggedCurry

/-!
# Hilbert-valued inverse-square Hardy inequality

Three-dimensional Hilbert-valued Hardy, `∫ ‖f(x)‖² / |x|² ≤ 4 ∫ ‖∇f(x)‖²`, is applied to
`f_r = k_r^{1/2} F`, with `F` the tagged column.

This file proves that inequality for every square-integrable function `f : ℝ³ → H` with values
in a separable complex Hilbert space and a square-integrable weak gradient in the Bochner sense
(`HasHilbertWeakGradient`): `∫ (∂_v φ) f = -∫ φ ∑ₐ vₐ gₐ` for every smooth compactly supported
real test `φ` and direction `v`. The constant `4` is sharp and the pole `R` is arbitrary
(`hardy_hilbert`, `hardy_hilbert_integrable`, `hardy_hilbert_integral`).

Proof: expand in a Hilbert basis `bᵢ` (countable since `H` is separable). The real and imaginary
parts of each coordinate `⟪bᵢ, f⟫` are real `H¹(ℝ³)` functions whose weak gradients are the
corresponding parts of `⟪bᵢ, gₐ⟫` (`component_isH1Gradient`). The scalar sharp Hardy inequality
of the trunk (`hardy_inverseSquare_h1`) applies to each, and Parseval sums the coordinates.
No chain rule for `‖f‖` is needed.

`ColumnSpace S n` is separable, so this applies to the tagged column once its lift
`k_r^{1/2} F` is shown to have a Hilbert weak gradient on `ℝ³` (open; see the g1c report).
-/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace ContDiff

namespace ThermalCrystals.Ground

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `g a` is the weak derivative of `f : ℝ³ → H` along the `a`-th coordinate, in the Bochner
sense: `∫ (∂_v φ) • f = -∫ φ • ∑ₐ vₐ • gₐ` for every smooth compactly supported real test `φ`
and every direction `v`. This is the Hilbert-valued analogue of
`RealAnalysis.C2WeakGradient.HasWeakGradient`. -/
def HasHilbertWeakGradient (f : Phys → H) (g : Fin 3 → Phys → H) : Prop :=
  ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ v : Phys,
    ∫ x, fderiv ℝ φ x v • f x = -∫ x, φ x • ∑ a, v a • g a x

/-- An orthonormal basis of a separable Hilbert space is countable. -/
theorem hilbertBasis_countable [TopologicalSpace.SeparableSpace H] {ι : Type*}
    (b : HilbertBasis ι ℂ H) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i => Metric.ball (b i) (1 / 2)) ?_
    (fun _ => Metric.isOpen_ball) (fun i => ⟨b i, Metric.mem_ball_self (by norm_num)⟩)
  intro i j hij
  refine Set.disjoint_left.2 fun y hi hj => ?_
  have hi' : dist y (b i) < 1 / 2 := hi
  have hj' : dist y (b j) < 1 / 2 := hj
  have h1 : dist (b i) (b j) < 1 := by
    calc dist (b i) (b j) ≤ dist (b i) y + dist y (b j) := dist_triangle _ _ _
      _ < 1 / 2 + 1 / 2 := add_lt_add (by rw [dist_comm]; exact hi') hj'
      _ = 1 := by norm_num
  have h2 : ‖b i - b j‖ ^ 2 = 2 := by
    rw [@norm_sub_sq ℂ, b.orthonormal.1 i, b.orthonormal.1 j, b.orthonormal.2 hij]
    norm_num
  rw [dist_eq_norm] at h1
  nlinarith [norm_nonneg (b i - b j)]

/-- Parseval in squared-norm form. -/
theorem hilbertBasis_hasSum_norm_inner_sq {ι : Type*} (b : HilbertBasis ι ℂ H) (y : H) :
    HasSum (fun i => ‖⟪b i, y⟫_ℂ‖ ^ 2) (‖y‖ ^ 2) := by
  have h := Complex.reCLM.hasSum (b.hasSum_inner_mul_inner y y)
  have e1 (i : ι) : Complex.reCLM (⟪y, b i⟫_ℂ * ⟪b i, y⟫_ℂ) = ‖⟪b i, y⟫_ℂ‖ ^ 2 := by
    rw [← inner_conj_symm, Complex.conj_mul']
    simp [← Complex.ofReal_pow]
  have e2 : Complex.reCLM ⟪y, y⟫_ℂ = ‖y‖ ^ 2 := by
    simp [← Complex.ofReal_pow]
  simp only [e1, e2] at h
  exact h

/-- Each real coordinate functional of an `H`-valued `H¹` function is a real `H¹` function,
with the corresponding coordinates of the gradient. -/
theorem component_isH1Gradient [CompleteSpace H] (L : H →L[ℝ] ℝ) {f : Phys → H} {g : Fin 3 → Phys → H}
    (hf : MemLp f 2 volume) (hg : ∀ a, MemLp (g a) 2 volume) (hw : HasHilbertWeakGradient f g) :
    RealAnalysis.H1.IsH1Gradient (fun x => L (f x))
      (fun x => ∑ a, L (g a x) • EuclideanSpace.single a (1 : ℝ)) := by
  refine ⟨L.comp_memLp' hf, ?_, ?_⟩
  · refine memLp_finsetSum _ fun a _ => ?_
    exact ((ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single a (1 : ℝ))).comp L).comp_memLp' (hg a)
  intro φ hφ hcs v
  have hcont : Continuous fun x => fderiv ℝ φ x v :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (hφ.continuous_fderiv (by simp))
  have hint1 : Integrable (fun x => fderiv ℝ φ x v • f x) volume :=
    (hf.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      hcont (hcs.fderiv_apply ℝ v)
  have hsum : MemLp (fun x => ∑ a, v a • g a x) 2 volume :=
    memLp_finsetSum _ fun a _ => (hg a).const_smul (v a)
  have hint2 : Integrable (fun x => φ x • ∑ a, v a • g a x) volume :=
    (hsum.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      hφ.continuous hcs
  have h := congrArg L (hw φ hφ hcs v)
  rw [← L.integral_comp_comm hint1, map_neg, ← L.integral_comp_comm hint2] at h
  convert h using 1
  · congr 1
    funext x
    simp [map_smul, mul_comm]
  · congr 2
    funext x
    simp only [map_smul, map_sum, smul_eq_mul, sum_inner, real_inner_smul_left,
      EuclideanSpace.inner_single_left, map_one, one_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring

private def reInner (h : H) : H →L[ℝ] ℝ := Complex.reCLM.comp ((innerSL ℂ h).restrictScalars ℝ)

private def imInner (h : H) : H →L[ℝ] ℝ := Complex.imCLM.comp ((innerSL ℂ h).restrictScalars ℝ)

private theorem reInner_apply (h y : H) : reInner h y = (⟪h, y⟫_ℂ).re := rfl

private theorem imInner_apply (h y : H) : imInner h y = (⟪h, y⟫_ℂ).im := rfl

private theorem norm_sq_gradVec (c : Fin 3 → ℝ) :
    ‖∑ a, c a • EuclideanSpace.single a (1 : ℝ)‖ ^ 2 = ∑ a, c a ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [Pi.single_apply, mul_ite]

/-- The scalar Hardy bound of one real coordinate, in `ℝ≥0∞`. -/
private theorem component_hardy [CompleteSpace H] (R : Phys) (L : H →L[ℝ] ℝ) {f : Phys → H}
    {g : Fin 3 → Phys → H} (hf : MemLp f 2 volume) (hg : ∀ a, MemLp (g a) 2 volume)
    (hw : HasHilbertWeakGradient f g) :
    ∫⁻ x, ENNReal.ofReal (L (f x) ^ 2 / ‖x - R‖ ^ 2) ≤
      4 * ∫⁻ x, ∑ a, ENNReal.ofReal (L (g a x) ^ 2) := by
  have hG := component_isH1Gradient L hf hg hw
  obtain ⟨hi, hb⟩ := AdjointCoulomb.hardy_inverseSquare_h1 R hG
  have hGi : Integrable (fun x => ‖∑ a, L (g a x) • EuclideanSpace.single a (1 : ℝ)‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hG.2.1.aestronglyMeasurable).1 hG.2.1
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => by positivity)]
  calc ENNReal.ofReal (∫ x, L (f x) ^ 2 / ‖x - R‖ ^ 2)
      ≤ ENNReal.ofReal (4 * ∫ x, ‖∑ a, L (g a x) • EuclideanSpace.single a (1 : ℝ)‖ ^ 2) :=
        ENNReal.ofReal_le_ofReal hb
    _ = 4 * ∫⁻ x, ENNReal.ofReal (‖∑ a, L (g a x) • EuclideanSpace.single a (1 : ℝ)‖ ^ 2) := by
        rw [ENNReal.ofReal_mul (by norm_num),
          ofReal_integral_eq_lintegral_ofReal hGi (ae_of_all _ fun _ => sq_nonneg _)]
        norm_num
    _ = 4 * ∫⁻ x, ∑ a, ENNReal.ofReal (L (g a x) ^ 2) := by
        congr 1
        refine lintegral_congr fun x => ?_
        rw [norm_sq_gradVec, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]

private theorem ofReal_re_im (z : ℂ) (d : ℝ) (hd : 0 ≤ d) :
    ENNReal.ofReal (z.re ^ 2 / d) + ENNReal.ofReal (z.im ^ 2 / d) = ENNReal.ofReal (‖z‖ ^ 2 / d) := by
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div, Complex.sq_norm,
    Complex.normSq_apply]
  ring_nf

private theorem ofReal_re_im' (z : ℂ) :
    ENNReal.ofReal (z.re ^ 2) + ENNReal.ofReal (z.im ^ 2) = ‖z‖ₑ ^ 2 := by
  have h := ofReal_re_im z 1 zero_le_one
  simp only [div_one] at h
  rw [h, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- **Hilbert-valued Hardy, `ℝ≥0∞` form.** For `f ∈ L²(ℝ³; H)` with a square-integrable
Bochner weak gradient `g`, and any pole `R`, `∫ ‖f‖²/|x - R|² ≤ 4 ∫ ∑ₐ ‖gₐ‖²`. -/
theorem hardy_hilbert [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (R : Phys) {f : Phys → H}
    {g : Fin 3 → Phys → H} (hf : MemLp f 2 volume) (hg : ∀ a, MemLp (g a) 2 volume)
    (hw : HasHilbertWeakGradient f g) :
    ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2 / ‖x - R‖ ^ 2) ≤ 4 * ∫⁻ x, ∑ a, ‖g a x‖ₑ ^ 2 := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  have : Countable w := hilbertBasis_countable b
  have hdist (x : Phys) : 0 ≤ ‖x - R‖ ^ 2 := sq_nonneg _
  -- Parseval, pointwise
  have hleft (x : Phys) : ENNReal.ofReal (‖f x‖ ^ 2 / ‖x - R‖ ^ 2) =
      ∑' i, (ENNReal.ofReal ((reInner (b i) (f x)) ^ 2 / ‖x - R‖ ^ 2) +
        ENNReal.ofReal ((imInner (b i) (f x)) ^ 2 / ‖x - R‖ ^ 2)) := by
    have hs := ((hilbertBasis_hasSum_norm_inner_sq b (f x)).div_const (‖x - R‖ ^ 2))
    rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs.summable]
    refine tsum_congr fun i => ?_
    rw [reInner_apply, imInner_apply, ofReal_re_im _ _ (hdist x)]
  have hright (x : Phys) : ∑ a, ‖g a x‖ₑ ^ 2 =
      ∑' i, (∑ a, ENNReal.ofReal ((reInner (b i) (g a x)) ^ 2) +
        ∑ a, ENNReal.ofReal ((imInner (b i) (g a x)) ^ 2)) := by
    simp_rw [← Finset.sum_add_distrib]
    rw [Summable.tsum_finsetSum (fun a _ => CompleteLattice.summable)]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hs := hilbertBasis_hasSum_norm_inner_sq b (g a x)
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← hs.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs.summable]
    refine tsum_congr fun i => ?_
    rw [reInner_apply, imInner_apply, ofReal_re_im', ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hmf : AEStronglyMeasurable f volume := hf.aestronglyMeasurable
  have hmeasL (L : H →L[ℝ] ℝ) : AEMeasurable (fun x => ENNReal.ofReal (L (f x) ^ 2 / ‖x - R‖ ^ 2))
      volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (((L.continuous.comp_aestronglyMeasurable hmf).aemeasurable.pow_const 2).div
        ((continuous_id.sub continuous_const).norm.pow 2).measurable.aemeasurable)
  have hmeasG (L : H →L[ℝ] ℝ) : AEMeasurable (fun x => ∑ a, ENNReal.ofReal (L (g a x) ^ 2))
      volume := by
    refine Finset.univ.aemeasurable_fun_sum fun a _ => ?_
    have h1 : AEMeasurable (fun x => L (g a x)) volume :=
      (L.continuous.comp_aestronglyMeasurable (hg a).aestronglyMeasurable).aemeasurable
    exact ENNReal.measurable_ofReal.comp_aemeasurable (h1.pow_const 2)
  have hA (i : w) : AEMeasurable (fun x =>
      ENNReal.ofReal ((reInner (b i) (f x)) ^ 2 / ‖x - R‖ ^ 2) +
        ENNReal.ofReal ((imInner (b i) (f x)) ^ 2 / ‖x - R‖ ^ 2)) volume :=
    (hmeasL _).add (hmeasL _)
  have hB (i : w) : AEMeasurable (fun x =>
      ∑ a, ENNReal.ofReal ((reInner (b i) (g a x)) ^ 2) +
        ∑ a, ENNReal.ofReal ((imInner (b i) (g a x)) ^ 2)) volume :=
    (hmeasG _).add (hmeasG _)
  simp_rw [hleft, hright]
  rw [lintegral_tsum hA, lintegral_tsum hB, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun i => ?_
  rw [lintegral_add_left' (hmeasL _), lintegral_add_left' (hmeasG _), mul_add]
  exact add_le_add (component_hardy R _ hf hg hw) (component_hardy R _ hf hg hw)

/-- The singular weight is integrable against `‖f‖²`. -/
theorem hardy_hilbert_integrable [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (R : Phys) {f : Phys → H}
    {g : Fin 3 → Phys → H} (hf : MemLp f 2 volume) (hg : ∀ a, MemLp (g a) 2 volume)
    (hw : HasHilbertWeakGradient f g) :
    Integrable (fun x => ‖f x‖ ^ 2 / ‖x - R‖ ^ 2) volume := by
  have hfin : ∫⁻ x, ∑ a, ‖g a x‖ₑ ^ 2 < (⊤ : ℝ≥0∞) := by
    rw [lintegral_finsetSum' _ fun a _ => (hg a).aestronglyMeasurable.eNorm.pow_const 2]
    exact ENNReal.sum_lt_top.2 fun a _ =>
      (memLp_two_iff_lintegral (hg a).aestronglyMeasurable).1 (hg a)
  refine ⟨((hf.aestronglyMeasurable.norm.pow 2).aemeasurable.div
    ((continuous_id.sub continuous_const).norm.pow 2).measurable.aemeasurable).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => by positivity)]
  exact (hardy_hilbert R hf hg hw).trans_lt (ENNReal.mul_lt_top (by norm_num) hfin)

/-- **Hilbert-valued Hardy, real form.**
`∫ ‖f‖²/|x - R|² ≤ 4 ∫ ∑ₐ ‖gₐ‖²`. -/
theorem hardy_hilbert_integral [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (R : Phys) {f : Phys → H}
    {g : Fin 3 → Phys → H} (hf : MemLp f 2 volume) (hg : ∀ a, MemLp (g a) 2 volume)
    (hw : HasHilbertWeakGradient f g) :
    ∫ x, ‖f x‖ ^ 2 / ‖x - R‖ ^ 2 ≤ 4 * ∫ x, ∑ a, ‖g a x‖ ^ 2 := by
  have hgi (a : Fin 3) : Integrable (fun x => ‖g a x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (hg a).aestronglyMeasurable).1 (hg a)
  have hsi : Integrable (fun x => ∑ a, ‖g a x‖ ^ 2) volume := integrable_finsetSum _ fun a _ => hgi a
  have h := hardy_hilbert R hf hg hw
  rw [← ofReal_integral_eq_lintegral_ofReal (hardy_hilbert_integrable R hf hg hw)
    (ae_of_all _ fun _ => by positivity)] at h
  have he : ∫⁻ x, ∑ a, ‖g a x‖ₑ ^ 2 = ENNReal.ofReal (∫ x, ∑ a, ‖g a x‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hsi (ae_of_all _ fun _ => by positivity)]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [he, ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num)
    (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))).1 h

end ThermalCrystals.Ground
