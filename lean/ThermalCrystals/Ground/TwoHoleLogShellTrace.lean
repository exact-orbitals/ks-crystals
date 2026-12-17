import ThermalCrystals.Ground.TwoHoleLeafStatements
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.MeasureTheory.Measure.OpenPos
import ThermalCrystals.Ground.GenericConormalPhysicalRepresentativeSlice
import ThermalCrystals.Ground.AngularHardyTransferBase
import ThermalCrystals.Ground.AngularHardyTransferRadial
import ThermalCrystals.Ground.HilbertHardyFirst
import ThermalCrystals.Ground.PartialWavePuncture

noncomputable section


open MeasureTheory Set Metric Filter Module MvPolynomial
open scoped ContDiff ENNReal Topology

namespace ThermalCrystals.Ground

universe u

namespace LogShellTrace

open private slabBump slab slab_smooth slab_zero_near slab_derivative slab_integral_tendsto from
  ThermalCrystals.Ground.PartialWavePuncture
open private divergence_radTest from ThermalCrystals.Ground.AngularHardyTransferRadial

variable {E H : Type*} [MeasurableSpace E] [TopologicalSpace E] [T2Space E]
  [OpensMeasurableSpace E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private def cuspGauge {n : ℕ} (ζ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (ζ * ‖x‖)

private def cuspDirection {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  x i / ‖x‖

private def cuspDirectionDerivative {n : ℕ} (i j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((if i = j then 1 else 0) - cuspDirection i x * cuspDirection j x) / ‖x‖

private theorem cuspDirection_memLp_top {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (i : Fin n) : MemLp (cuspDirection i) ∞ μ := by
  have m := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.measurable.div
    continuous_norm.measurable
  refine memLp_top_of_bound m.aestronglyMeasurable 1 (.of_forall fun x => ?_)
  change ‖x i / ‖x‖‖ ≤ 1
  rw [Real.norm_eq_abs, abs_div, abs_norm]
  by_cases h : x = 0
  · simp [h]
  exact (div_le_one (norm_pos_iff.mpr h)).mpr (PiLp.norm_apply_le x i)

private theorem cusp_norm_hasFDerivAt {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hn := norm_pos_iff.mpr hx
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (by positivity)
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  apply h.congr_fderiv
  ext
  simp
  field_simp

private theorem gauge_partial {n : ℕ} (ζ : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) (i : Fin n) :
    fderiv ℝ (cuspGauge ζ) x (EuclideanSpace.single i 1) =
      (ζ * cuspDirection i x) * cuspGauge ζ x := by
  have grad : HasDerivAt (fun r : ℝ => Real.exp (ζ * r)) (Real.exp (ζ * ‖x‖) * ζ) ‖x‖ := by
    simpa using (((hasDerivAt_id ‖x‖).const_mul ζ).exp)
  have e := grad.comp_hasFDerivAt x (cusp_norm_hasFDerivAt hx)
  change HasFDerivAt (cuspGauge ζ) _ x at e
  rw [e.fderiv]
  simp [cuspGauge, cuspDirection, EuclideanSpace.inner_single_right, div_eq_mul_inv]
  ring

private theorem cuspDirection_partial {n : ℕ} (i j : Fin n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    fderiv ℝ (cuspDirection i) x (EuclideanSpace.single j 1) = cuspDirectionDerivative i j x := by
  classical
  have z := (hasDerivAt_inv (norm_ne_zero_iff.mpr hx)).comp_hasFDerivAt x (cusp_norm_hasFDerivAt hx)
  have h := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.mul z
  change HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) => x i * ‖x‖⁻¹) _ x at h
  rw [show cuspDirection i = (fun x : EuclideanSpace ℝ (Fin n) => x i * ‖x‖⁻¹) by
    funext; simp [cuspDirection, div_eq_mul_inv]]
  rw [h.fderiv]
  simp [cuspDirectionDerivative, cuspDirection, EuclideanSpace.inner_single_right,
    PiLp.single_apply, eq_comm]
  split <;> field_simp [norm_ne_zero_iff.mpr hx] <;> ring

private theorem smooth_multiplier_on_test {n : ℕ} (m : EuclideanSpace ℝ (Fin n) → ℝ)
    (hm : ∀ x ≠ 0, ContDiffAt ℝ ∞ m x) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (away : 0 ∉ tsupport φ) :
    ∃ g : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ g ∧ ∀ x ∈ tsupport φ, g =ᶠ[𝓝 x] m := by
  obtain ⟨a, pa, ball⟩ := Metric.mem_nhds_iff.mp ((isClosed_tsupport φ).isOpen_compl.mem_nhds away)
  let B : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := {
    rIn := a / 4, rOut := a / 2, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  let g (x : EuclideanSpace ℝ (Fin n)) := (1 - B x) * m x
  refine ⟨g, contDiff_iff_contDiffAt.mpr (fun x => ?_), ?_⟩
  · by_cases h : x = 0
    · subst x
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [B.eventuallyEq_one] with x hx
      simp [g, hx]
    exact ((contDiff_const.sub B.contDiff).contDiffAt).mul (hm x h)
  · intro x hx
    have outside : x ∉ tsupport (⇑B) := by
      rw [B.tsupport_eq]
      intro h
      have dist := Metric.mem_closedBall.mp h
      apply ball (Metric.mem_ball.mpr (dist.trans_lt (show B.rOut < a by dsimp [B]; linarith))) hx
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp outside] with t ht
    simp [g, ht]

private def cuspGaugeJet (g : E → ℝ) (d : Fin 3 → E → ℝ)
    (dd : Fin 3 → Fin 3 → E → ℝ) (ζ : ℝ)
    (J : List (Fin 3) → E → H) : List (Fin 3) → E → H
  | [], x => g x • J [] x
  | [i], x => g x • J [i] x + (ζ * d i x) • (g x • J [] x)
  | i :: j :: _, x =>
      g x • J [i, j] x + (ζ * d i x) • (g x • J [j] x) +
        (ζ * d j x) • (g x • J [i] x) +
        (ζ * dd j i x + ζ ^ 2 * d j x * d i x) • (g x • J [] x)

@[simp] private theorem cuspGaugeJet_nil (g : E → ℝ) (d : Fin 3 → E → ℝ)
    (dd : Fin 3 → Fin 3 → E → ℝ) (ζ : ℝ) (J : List (Fin 3) → E → H) (x : E) :
    cuspGaugeJet g d dd ζ J [] x = g x • J [] x := rfl

@[simp] private theorem cuspGaugeJet_one (g : E → ℝ) (d : Fin 3 → E → ℝ)
    (dd : Fin 3 → Fin 3 → E → ℝ) (ζ : ℝ) (J : List (Fin 3) → E → H) (i : Fin 3) (x : E) :
    cuspGaugeJet g d dd ζ J [i] x = g x • J [i] x + (ζ * d i x) • (g x • J [] x) := rfl

@[simp] private theorem cuspGaugeJet_two (g : E → ℝ) (d : Fin 3 → E → ℝ)
    (dd : Fin 3 → Fin 3 → E → ℝ) (ζ : ℝ) (J : List (Fin 3) → E → H)
    (i j : Fin 3) (w : List (Fin 3)) (x : E) :
    cuspGaugeJet g d dd ζ J (i :: j :: w) x =
      g x • J [i, j] x + (ζ * d i x) • (g x • J [j] x) +
        (ζ * d j x) • (g x • J [i] x) +
        (ζ * dd j i x + ζ ^ 2 * d j x * d i x) • (g x • J [] x) := rfl

private theorem integral_norm_sq_add_le {μ : Measure E} {f₁ f₂ : E → H}
    (hf₁ : MemLp f₁ 2 μ) (hf₂ : MemLp f₂ 2 μ) :
    (∫ x, ‖f₁ x + f₂ x‖ ^ 2 ∂μ) ≤
      2 * (∫ x, ‖f₁ x‖ ^ 2 ∂μ) + 2 * (∫ x, ‖f₂ x‖ ^ 2 ∂μ) := by
  have hsum : MemLp (fun x => f₁ x + f₂ x) 2 μ := hf₁.add hf₂
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hf₁.integrable_norm_pow (by norm_num)).const_mul 2)
      ((hf₂.integrable_norm_pow (by norm_num)).const_mul 2)]
  apply integral_mono_ae (hsum.integrable_norm_pow (by norm_num))
    (((hf₁.integrable_norm_pow (by norm_num)).const_mul 2).add
      ((hf₂.integrable_norm_pow (by norm_num)).const_mul 2))
  filter_upwards with x
  have h := norm_add_le (f₁ x) (f₂ x)
  change ‖f₁ x + f₂ x‖ ^ 2 ≤ 2 * ‖f₁ x‖ ^ 2 + 2 * ‖f₂ x‖ ^ 2
  nlinarith [sq_nonneg (‖f₁ x‖ - ‖f₂ x‖), norm_nonneg (f₁ x + f₂ x),
    norm_nonneg (f₁ x), norm_nonneg (f₂ x)]

private theorem integral_norm_sq_smul_le {μ : Measure E} {M : ℝ}
    {g : E → ℝ} {f : E → H} (hf : MemLp f 2 μ) (hgf : MemLp (fun x => g x • f x) 2 μ)
    (hbound : ∀ᵐ x ∂μ, ‖g x • f x‖ ≤ M * ‖f x‖) :
    (∫ x, ‖g x • f x‖ ^ 2 ∂μ) ≤ M ^ 2 * ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← integral_const_mul]
  apply integral_mono_ae (hgf.integrable_norm_pow (by norm_num))
    ((hf.integrable_norm_pow (by norm_num)).const_mul _)
  filter_upwards [hbound] with x hx
  nlinarith [norm_nonneg (g x • f x), norm_nonneg (f x)]

private theorem invNorm_memLp_and_integral [CompleteSpace H]
    {f : Phys → H} {g : Fin 3 → Phys → H}
    (hf : MemLp f 2 volume) (hg : ∀ j, MemLp (g j) 2 volume)
    (hw : HasHilbertWeakGradientN f g) :
    MemLp (fun x => ‖x‖⁻¹ • f x) 2 volume ∧
      (∫ x, ‖‖x‖⁻¹ • f x‖ ^ 2) ≤ 4 * ∑ j, ∫ x, ‖g j x‖ ^ 2 := by
  have h := hilbert_hardy_first_integral (by norm_num : 2 < 3) hf hg hw
  have he (x : Phys) :
      ‖‖x‖⁻¹ • f x‖ ^ 2 = ‖f x‖ ^ 2 * ‖x‖ ^ (-(2 : ℝ)) := by
    simp only [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, mul_pow, inv_pow,
      Real.rpow_neg (norm_nonneg _), Real.rpow_two]
    ring
  have hi : Integrable (fun x => ‖‖x‖⁻¹ • f x‖ ^ 2) volume := by
    simpa only [he] using h.1
  have hm : MemLp (fun x => ‖x‖⁻¹ • f x) 2 volume :=
    (memLp_two_iff_integrable_sq_norm
      (continuous_norm.measurable.inv.aestronglyMeasurable.smul hf.aestronglyMeasurable)).mpr hi
  have hb : (∫ x : Phys, ‖f x‖ ^ 2 * ‖x‖ ^ (-(2 : ℝ))) ≤
      4 * ∑ j, ∫ x : Phys, ‖g j x‖ ^ 2 := by
    convert h.2 using 1 <;> norm_num
  refine ⟨hm, ?_⟩
  simpa only [he] using hb

omit [InnerProductSpace ℝ H] in
private theorem integrable_test_smul_on [NormedSpace ℝ H] {μ : Measure E} {U : Set E} {f : E → H}
    (hf : LocallyIntegrableOn f U μ) {a : E → ℝ} (ha : Continuous a)
    (hc : HasCompactSupport a) (hs : tsupport a ⊆ U) :
    Integrable (fun x => a x • f x) μ := by
  have h1 : IntegrableOn (fun x => a x • f x) (tsupport a) μ :=
    (hf.integrableOn_compact_subset hs hc.isCompact).continuousOn_smul
      ha.continuousOn hc.isCompact
  refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).1 h1
  by_contra hx'
  exact hx (by simp only [image_eq_zero_of_notMem_tsupport hx', zero_smul])

private theorem memLp_locallyIntegrableOn {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → H} (hf : MemLp f 2 (volume.restrict U)) :
    LocallyIntegrableOn f U volume :=
  locallyIntegrableOn_of_locallyIntegrable_restrict (hf.locallyIntegrable (by norm_num))

private theorem locallyIntegrableOn_sum {ι : Type*} (s : Finset ι) {f : ι → E → H}
    {U : Set E} {μ : Measure E} [IsLocallyFiniteMeasure μ]
    (h : ∀ i ∈ s, LocallyIntegrableOn (f i) U μ) :
    LocallyIntegrableOn (fun x => ∑ i ∈ s, f i x) U μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (locallyIntegrable_const (0 : H)).locallyIntegrableOn U
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).add
        (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

private def WeakOn {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → H) (g : Fin n → EuclideanSpace ℝ (Fin n) → H) : Prop :=
  ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ U → ∀ v, (∫ x, fderiv ℝ φ x v • f x) =
      -∫ x, φ x • ∑ j, v j • g j x

private theorem weakOn_of_offZero {n : ℕ} (hn : 2 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → H}
    {g : Fin n → EuclideanSpace ℝ (Fin n) → H}
    (hf : MemLp f 2 (volume.restrict U)) (hg : ∀ j, MemLp (g j) 2 (volume.restrict U))
    (hweak : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U → 0 ∉ tsupport φ → ∀ v, (∫ x, fderiv ℝ φ x v • f x) =
        -∫ x, φ x • ∑ j, v j • g j x) : WeakOn U f g := by
  intro φ hd hc hs v
  let p := ℝ ∙ v
  have hp : p < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro he
    have hdim : finrank ℝ p ≤ 1 := (finrank_span_le_card ({v} : Set (EuclideanSpace ℝ (Fin n)))).trans (by simp)
    rw [he, finrank_top] at hdim
    simp only [finrank_euclideanSpace_fin] at hdim
    omega
  obtain ⟨l, hne, hker⟩ := p.exists_le_ker_of_lt_top hp
  let L := LinearMap.toContinuousLinearMap l
  have hv : L v = 0 := hker (Submodule.subset_span (Set.mem_singleton v))
  let D (x : EuclideanSpace ℝ (Fin n)) := fderiv ℝ φ x v
  let C (m : ℕ) (x : EuclideanSpace ℝ (Fin n)) := slab L m x * φ x
  have hD : Integrable (fun x => D x • f x) := integrable_test_smul_on
    (memLp_locallyIntegrableOn hf)
    ((ContinuousLinearMap.apply ℝ ℝ _).continuous.comp (hd.continuous_fderiv (by simp)))
    (hc.fderiv_apply ℝ v) ((tsupport_fderiv_apply_subset ℝ v).trans hs)
  have hg' : MemLp (fun x => ∑ j, v j • g j x) 2 (volume.restrict U) :=
    memLp_finsetSum _ (fun j _ => (hg j).const_smul (v j))
  have hG : Integrable (fun x => φ x • ∑ j, v j • g j x) :=
    integrable_test_smul_on (memLp_locallyIntegrableOn hg') hd.continuous hc hs
  have hcut (m : ℕ) : (∫ x, slab L m x • (D x • f x)) =
      -∫ x, slab L m x • (φ x • ∑ j, v j • g j x) := by
    have hzero : 0 ∉ tsupport (C m) := notMem_tsupport_iff_eventuallyEq.mpr <|
      (slab_zero_near L m).mono (fun x hx => by simp [C, show slab L m x = 0 from hx])
    have hw := hweak (C m) ((slab_smooth L m).mul hd) hc.mul_left
      ((tsupport_mul_subset_right (f := slab L m) (g := φ)).trans hs) hzero v
    have hder (x : EuclideanSpace ℝ (Fin n)) : fderiv ℝ (C m) x v = slab L m x * D x := by
      have h := (((slab_smooth L m).differentiable (by simp)).differentiableAt.hasFDerivAt).mul
        ((hd.differentiable (by simp)).differentiableAt (x := x)).hasFDerivAt
      rw [show fderiv ℝ (C m) x = _ from h.fderiv]
      simp [slab_derivative L m hv, D]
    simpa only [hder, C, mul_smul] using hw
  exact tendsto_nhds_unique (slab_integral_tendsto L hne hD)
    ((slab_integral_tendsto L hne hG).neg.congr (fun m => (hcut m).symm))

private theorem weakOn_smooth_smul {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → H} {g : Fin n → EuclideanSpace ℝ (Fin n) → H}
    (hg : WeakOn U f g) (hf : LocallyIntegrableOn f U volume)
    (hgi : ∀ j, LocallyIntegrableOn (g j) U volume) {χ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hχ : ContDiff ℝ ∞ χ) : WeakOn U (fun x => χ x • f x) (fun j x =>
      (fderiv ℝ χ x (EuclideanSpace.single j (1 : ℝ))) • f x + χ x • g j x) := by
  intro φ hφ hc hs v
  let d := fun (a : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) =>
    fderiv ℝ a x v
  have hd (a : EuclideanSpace ℝ (Fin n) → ℝ) (ha : ContDiff ℝ ∞ a) : Continuous (d a) :=
    (ha.continuous_fderiv (by simp)).clm_apply continuous_const
  have htest := hg (fun x => φ x * χ x) (hφ.mul hχ) hc.mul_right
    ((tsupport_mul_subset_left (f := φ) (g := χ)).trans hs) v
  let A := fun x => (d φ x * χ x) • f x
  let B := fun x => (φ x * d χ x) • f x
  let C := fun x => (φ x * χ x) • ∑ j, v j • g j x
  have hiA : Integrable A := integrable_test_smul_on hf ((hd φ hφ).mul hχ.continuous)
    (hc.fderiv_apply ℝ v).mul_right
    ((tsupport_mul_subset_left (f := d φ) (g := χ)).trans
      ((tsupport_fderiv_apply_subset ℝ v).trans hs))
  have hiB : Integrable B := integrable_test_smul_on hf (hφ.continuous.mul (hd χ hχ)) hc.mul_right
    ((tsupport_mul_subset_left (f := φ) (g := d χ)).trans hs)
  have hsx (x : EuclideanSpace ℝ (Fin n)) :
      φ x • ∑ j, v j • (fderiv ℝ χ x (EuclideanSpace.single j (1 : ℝ)) • f x + χ x • g j x) =
        B x + C x := by
    simp only [B, C, d, smul_add, Finset.sum_add_distrib, smul_smul]
    have dir : fderiv ℝ χ x v = ∑ j, v j * fderiv ℝ χ x (EuclideanSpace.single j (1 : ℝ)) := by
      have hv : v = ∑ j, v j • EuclideanSpace.single j (1 : ℝ) := by
        simpa using ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v).symm
      conv_lhs => rw [hv, map_sum]
      simp only [map_smul, smul_eq_mul]
    rw [dir]
    simp only [Finset.mul_sum, Finset.sum_smul, Finset.smul_sum, smul_smul]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    ring
  have ht : ∫ x, A x + B x = -∫ x, C x := by
    convert htest using 1
    congr 1
    funext x
    rw [fderiv_fun_mul (hφ.differentiable (by simp) x) (hχ.differentiable (by simp) x)]
    simp [A, B, d, add_smul, add_comm, mul_comm]
  rw [integral_add hiA hiB] at ht
  have hsum : LocallyIntegrableOn (fun x => ∑ j, v j • g j x) U volume :=
    locallyIntegrableOn_sum Finset.univ (fun j _ => (hgi j).smul (v j))
  have hiC : Integrable C := integrable_test_smul_on hsum
    (hφ.continuous.mul hχ.continuous) hc.mul_right
    ((tsupport_mul_subset_left (f := φ) (g := χ)).trans hs)
  have hl : (fun x => fderiv ℝ φ x v • χ x • f x) = A := by
    funext x
    exact smul_smul _ _ _
  rw [hl]
  simp_rw [hsx]
  rw [integral_add hiB hiC]
  rw [← add_eq_zero_iff_eq_neg] at ht ⊢
  rwa [← add_assoc]

private theorem weakOn_smul_off_pole {n : ℕ} (hn : 2 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (m : EuclideanSpace ℝ (Fin n) → ℝ)
    (smoothM : ∀ x ≠ 0, ContDiffAt ℝ ∞ m x) {dm : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (partialM : ∀ x ≠ 0, ∀ i, fderiv ℝ m x (EuclideanSpace.single i 1) = dm i x)
    {f : EuclideanSpace ℝ (Fin n) → H} {df : Fin n → EuclideanSpace ℝ (Fin n) → H}
    (mf : MemLp f 2 (volume.restrict U)) (mdf : ∀ i, MemLp (df i) 2 (volume.restrict U))
    (weak : WeakOn U f df) (mv : MemLp (fun x => m x • f x) 2 (volume.restrict U))
    (md : ∀ i, MemLp (fun x => dm i x • f x + m x • df i x) 2 (volume.restrict U)) :
    WeakOn U (fun x => m x • f x) (fun i x => dm i x • f x + m x • df i x) := by
  apply weakOn_of_offZero hn mv md
  intro φ smooth compact hs away v
  obtain ⟨g, sg, agree⟩ := smooth_multiplier_on_test m smoothM away
  have hw := weakOn_smooth_smul weak (memLp_locallyIntegrableOn mf)
    (fun i => memLp_locallyIntegrableOn (mdf i)) sg φ smooth compact hs v
  convert hw using 1
  · apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    change fderiv ℝ φ x v • m x • f x = fderiv ℝ φ x v • g x • f x
    by_cases h : x ∈ tsupport φ
    · rw [(agree x h).self_of_nhds]
    simp [fderiv_of_notMem_tsupport ℝ h]
  · congr 1
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    by_cases h : x ∈ tsupport φ
    · have hx : x ≠ 0 := fun he => away (he ▸ h)
      have eqn := (agree x h).self_of_nhds
      have df' := (agree x h).fderiv_eq (𝕜 := ℝ)
      simp only [df', eqn, partialM x hx]
    simp only [image_eq_zero_of_notMem_tsupport h, zero_smul]

private theorem cuspGauge_weakOn {n : ℕ} (hn : 2 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (ζ : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → H} {df : Fin n → EuclideanSpace ℝ (Fin n) → H}
    (mf : MemLp f 2 (volume.restrict U)) (mdf : ∀ i, MemLp (df i) 2 (volume.restrict U))
    (weak : WeakOn U f df) (ef : MemLp (fun x => cuspGauge ζ x • f x) 2 (volume.restrict U))
    (edf : ∀ i, MemLp (fun x => cuspGauge ζ x • df i x) 2 (volume.restrict U)) :
    let D := fun i x => (ζ * cuspDirection i x) • (cuspGauge ζ x • f x) +
      cuspGauge ζ x • df i x
    (∀ i, MemLp (D i) 2 (volume.restrict U)) ∧ WeakOn U (fun x => cuspGauge ζ x • f x) D := by
  intro D
  have top (i : Fin n) : MemLp (cuspDirection i) ∞ (volume.restrict U) :=
    (cuspDirection_memLp_top i).mono_measure Measure.restrict_le_self
  have mD (i : Fin n) : MemLp (D i) 2 (volume.restrict U) :=
    (((top i).const_mul ζ).smul ef).add (edf i)
  refine ⟨mD, ?_⟩
  have eqn := weakOn_smul_off_pole hn (cuspGauge ζ)
    (fun x h => (contDiffAt_const.mul (contDiffAt_id.norm ℝ h)).exp)
    (fun x hx i => gauge_partial ζ hx i) mf mdf weak ef (fun i => by
      simpa only [D, smul_smul] using mD i)
  simpa only [D, smul_smul] using eqn

private theorem cuspDirection_weakOn {n : ℕ} (hn : 2 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (i : Fin n)
    {f : EuclideanSpace ℝ (Fin n) → H} {df : Fin n → EuclideanSpace ℝ (Fin n) → H}
    (mf : MemLp f 2 (volume.restrict U)) (mdf : ∀ j, MemLp (df j) 2 (volume.restrict U))
    (weak : WeakOn U f df) (hardy : MemLp (fun x => ‖x‖⁻¹ • f x) 2 (volume.restrict U)) :
    let D := fun j x => cuspDirectionDerivative i j x • f x + cuspDirection i x • df j x
    (∀ j, MemLp (D j) 2 (volume.restrict U)) ∧ WeakOn U (fun x => cuspDirection i x • f x) D := by
  intro D
  have top (j : Fin n) : MemLp (cuspDirection j) ∞ (volume.restrict U) :=
    (cuspDirection_memLp_top j).mono_measure Measure.restrict_le_self
  have mD (j : Fin n) : MemLp (D j) 2 (volume.restrict U) := by
    let C := fun x : EuclideanSpace ℝ (Fin n) =>
      (if i = j then (1 : ℝ) else 0) - cuspDirection i x * cuspDirection j x
    have mC : MemLp C ∞ (volume.restrict U) := (memLp_top_const (μ := volume.restrict U) _).sub
      ((top i).mul (top j))
    have h := (mC.smul (r := 2) hardy).add ((top i).smul (r := 2) (mdf j))
    change MemLp (fun x => C x • (‖x‖⁻¹ • f x) + cuspDirection i x • df j x)
      2 (volume.restrict U) at h
    simpa only [D, cuspDirectionDerivative, div_eq_mul_inv, C, smul_smul] using h
  refine ⟨mD, weakOn_smul_off_pole hn _ (fun x hx => ?_) (fun _ hx j => cuspDirection_partial i j hx)
    mf mdf weak ((top i).smul mf) mD⟩
  exact (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.contDiffAt.div
    (contDiffAt_id.norm ℝ hx) (norm_ne_zero_iff.mpr hx)

private theorem weakOn_smul {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → H} {g : Fin n → EuclideanSpace ℝ (Fin n) → H}
    (hw : WeakOn U f g) (c : ℝ) : WeakOn U (fun x => c • f x) (fun j x => c • g j x) := by
  intro φ hφ hc hs v
  calc ∫ x, fderiv ℝ φ x v • c • f x = ∫ x, c • (fderiv ℝ φ x v • f x) := by
        congr 1
        funext x
        exact smul_comm _ _ _
    _ = c • -∫ x, φ x • ∑ j, v j • g j x := by rw [integral_smul, hw φ hφ hc hs v]
    _ = -∫ x, c • (φ x • ∑ j, v j • g j x) := by rw [integral_smul, smul_neg]
    _ = -∫ x, φ x • ∑ j, v j • c • g j x := by
        congr 2
        funext x
        rw [smul_comm c (φ x), Finset.smul_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ => (smul_comm _ _ _).symm

private theorem weakOn_add {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {f f' : EuclideanSpace ℝ (Fin n) → H} {g g' : Fin n → EuclideanSpace ℝ (Fin n) → H}
    (hw : WeakOn U f g) (hw' : WeakOn U f' g')
    (hf : LocallyIntegrableOn f U volume) (hf' : LocallyIntegrableOn f' U volume)
    (hg : ∀ j, LocallyIntegrableOn (g j) U volume)
    (hg' : ∀ j, LocallyIntegrableOn (g' j) U volume) :
    WeakOn U (fun x => f x + f' x) (fun j x => g j x + g' j x) := by
  intro φ hφ hc hs v
  have hA (u : EuclideanSpace ℝ (Fin n) → H) (hu : LocallyIntegrableOn u U volume) :
      Integrable (fun x => fderiv ℝ φ x v • u x) := integrable_test_smul_on hu
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ v)
    ((tsupport_fderiv_apply_subset ℝ v).trans hs)
  have hB (G : Fin n → EuclideanSpace ℝ (Fin n) → H)
      (hG : ∀ j, LocallyIntegrableOn (G j) U volume) :
      Integrable (fun x => φ x • ∑ j, v j • G j x) := by
    have hsum : LocallyIntegrableOn (fun x => ∑ j, v j • G j x) U volume :=
      locallyIntegrableOn_sum Finset.univ (fun j _ => (hG j).smul (v j))
    exact integrable_test_smul_on hsum hφ.continuous hc hs
  simp only [smul_add, Finset.sum_add_distrib, integral_add (hA f hf) (hA f' hf'),
    integral_add (hB g hg) (hB g' hg'), hw φ hφ hc hs v, hw' φ hφ hc hs v, neg_add]

private theorem cuspGauge_memLp_ball {s : ℝ} (ζ : ℝ)
    {f : Phys → H} (hf : MemLp f 2 (volume.restrict (ball 0 s))) :
    MemLp (fun x => cuspGauge ζ x • f x) 2 (volume.restrict (ball 0 s)) := by
  let C := Real.exp (|ζ| * s)
  have cg : Continuous (cuspGauge (n := 3) ζ) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_norm)
  apply hf.of_le_mul (c := C) (cg.aestronglyMeasurable.smul hf.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  change ‖cuspGauge ζ x • f x‖ ≤ C * ‖f x‖
  rw [norm_smul, Real.norm_eq_abs]
  change |Real.exp (ζ * ‖x‖)| * ‖f x‖ ≤ C * ‖f x‖
  rw [abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  have hxs : ‖x‖ < s := by simpa [mem_ball_zero_iff] using hx
  exact (mul_le_mul_of_nonneg_right (le_abs_self ζ) (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left hxs.le (abs_nonneg ζ))

private theorem cuspGaugeJet_on_ball [CompleteSpace H]
    {s : ℝ} (hs : 0 < s) (ζ : ℝ) (J : List (Fin 3) → Phys → H)
    (hJ : IsHilbertSobolevJetOn (ball 0 s) 2 J)
    (hardy : MemLp (fun x => ‖x‖⁻¹ • J [] x) 2 (volume.restrict (ball 0 s))) :
    IsHilbertSobolevJetOn (ball 0 s) 2
      (cuspGaugeJet (cuspGauge ζ) cuspDirection cuspDirectionDerivative ζ J) := by
  let U := ball (0 : Phys) s
  let G := cuspGaugeJet (cuspGauge ζ) cuspDirection cuspDirectionDerivative ζ J
  have gm (w : List (Fin 3)) (hw : w.length ≤ 2) :
      MemLp (fun x => cuspGauge ζ x • J w x) 2 (volume.restrict U) :=
    cuspGauge_memLp_ball ζ (hJ.memLp w hw)
  have h0raw := cuspGauge_weakOn (U := U) (by norm_num) ζ
    (hJ.memLp [] (by simp)) (fun i => hJ.memLp [i] (by simp)) (hJ.weak [] (by simp))
    (gm [] (by simp)) (fun i => gm [i] (by simp))
  have h0 : (∀ i, MemLp (G [i]) 2 (volume.restrict U)) ∧ WeakOn U (G []) (fun i => G [i]) := by
    constructor
    · intro i
      apply (h0raw.1 i).ae_eq
      filter_upwards with x
      simp only [G, cuspGaugeJet_nil, cuspGaugeJet_one]
      module
    · have he : (fun i => G [i]) = fun i x =>
          (ζ * cuspDirection i x) • (cuspGauge ζ x • J [] x) + cuspGauge ζ x • J [i] x := by
        funext i x
        simp only [G, cuspGaugeJet_nil, cuspGaugeJet_one]
        module
      change WeakOn U (fun x => cuspGauge ζ x • J [] x) (fun i => G [i])
      rw [he]
      exact h0raw.2
  have gh : MemLp (fun x => cuspGauge ζ x • ‖x‖⁻¹ • J [] x) 2 (volume.restrict U) :=
    cuspGauge_memLp_ball ζ hardy
  have gh' : MemLp (fun x => ‖x‖⁻¹ • G [] x) 2 (volume.restrict U) := by
    apply gh.ae_eq
    filter_upwards with x
    simp only [G, cuspGaugeJet_nil]
    exact smul_comm _ _ _
  have hdir (j : Fin 3) := cuspDirection_weakOn (U := U) (by norm_num) j
    (gm [] (by simp)) h0.1 h0.2 gh'
  have h1 (j : Fin 3) := cuspGauge_weakOn (U := U) (by norm_num) ζ
    (hJ.memLp [j] (by simp)) (fun i => hJ.memLp [i, j] (by simp)) (hJ.weak [j] (by simp))
    (gm [j] (by simp)) (fun i => gm [i, j] (by simp))
  have top (j : Fin 3) : MemLp (cuspDirection j) ∞ (volume.restrict U) :=
    (cuspDirection_memLp_top j).mono_measure Measure.restrict_le_self
  have h2base (j : Fin 3) : MemLp (fun x => ζ • (cuspDirection j x • G [] x))
      2 (volume.restrict U) := by
    have h := ((top j).const_mul ζ).smul (r := 2) (gm [] (by simp))
    apply h.ae_eq
    filter_upwards with x
    change (ζ * cuspDirection j x) • (cuspGauge ζ x • J [] x) = ζ • (cuspDirection j x • G [] x)
    simp only [G, cuspGaugeJet_nil]
    module
  have hstep (j : Fin 3) : WeakOn U (G [j]) (fun i => G [i, j]) := by
    have h := weakOn_add (h1 j).2 (weakOn_smul (hdir j).2 ζ)
      (memLp_locallyIntegrableOn (gm [j] (by simp))) (memLp_locallyIntegrableOn (h2base j))
      (fun i => memLp_locallyIntegrableOn ((h1 j).1 i))
      (fun i => memLp_locallyIntegrableOn (((hdir j).1 i).const_smul ζ))
    have eb : (fun x => cuspGauge ζ x • J [j] x + ζ • (cuspDirection j x • G [] x)) = G [j] := by
      funext x
      simp only [G, cuspGaugeJet_nil, cuspGaugeJet_one]
      module
    have ed : (fun i x =>
        ((ζ * cuspDirection i x) • (cuspGauge ζ x • J [j] x) + cuspGauge ζ x • J [i, j] x) +
          ζ • (cuspDirectionDerivative j i x • G [] x + cuspDirection j x • G [i] x)) =
        (fun i => G [i, j]) := by
      funext i x
      simp only [G, cuspGaugeJet_nil, cuspGaugeJet_one, cuspGaugeJet_two, smul_add, smul_smul]
      module
    rw [← eb, ← ed]
    exact h
  have hmem : ∀ w, w.length ≤ 2 → MemLp (G w) 2 (volume.restrict U) := by
    intro w hw
    cases w with
    | nil => exact gm [] (by simp)
    | cons j w =>
        cases w with
        | nil => exact h0.1 j
        | cons k w =>
            have hw0 : w = [] := by
              cases w with
              | nil => rfl
              | cons l w => simp at hw
            subst w
            have hm := ((h1 k).1 j).add (((hdir k).1 j).const_smul ζ)
            have ed : (fun x =>
                ((ζ * cuspDirection j x) • (cuspGauge ζ x • J [k] x) +
                    cuspGauge ζ x • J [j, k] x) +
                  ζ • (cuspDirectionDerivative k j x • G [] x + cuspDirection k x • G [j] x)) =
                G [j, k] := by
              funext x
              simp only [G, cuspGaugeJet_nil, cuspGaugeJet_one, cuspGaugeJet_two,
                smul_add, smul_smul]
              module
            rw [← ed]
            exact hm
  refine ⟨hmem, ?_⟩
  intro w hw
  cases w with
  | nil => exact h0.2
  | cons j w =>
      have hw0 : w = [] := by
        cases w with
        | nil => rfl
        | cons k w => simp at hw
      subst w
      exact hstep j

private theorem memLp_smul_of_compact_support {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : MeasurableSet U) {f : EuclideanSpace ℝ (Fin n) → H}
    (hf : MemLp f 2 (volume.restrict U)) {χ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hχ : Continuous χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ U) :
    MemLp (fun x => χ x • f x) 2 volume := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hχ
  have hlocal : MemLp (fun x => χ x • f x) 2 (volume.restrict U) := by
    apply hf.of_le_mul (c := C) (hχ.aestronglyMeasurable.smul hf.aestronglyMeasurable)
    filter_upwards with x
    change ‖χ x • f x‖ ≤ C * ‖f x‖
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
  have heq : (fun x => χ x • f x) = U.indicator (fun x => χ x • f x) := by
    funext x
    by_cases hx : x ∈ U
    · simp [indicator_of_mem hx]
    · have hzero : χ x = 0 := image_eq_zero_of_notMem_tsupport (fun ht => hx (hs ht))
      simp [indicator_of_notMem hx, hzero]
  rw [heq]
  exact (memLp_indicator_iff_restrict hU.nullMeasurableSet).mpr hlocal

private theorem weakOn_smul_global {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → H} {g : Fin n → EuclideanSpace ℝ (Fin n) → H}
    (hg : WeakOn U f g) (hf : LocallyIntegrableOn f U volume)
    (hgi : ∀ j, LocallyIntegrableOn (g j) U volume) {χ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ) (hχU : tsupport χ ⊆ U) :
    HasHilbertWeakGradientN (fun x => χ x • f x) (fun j x =>
      (fderiv ℝ χ x (EuclideanSpace.single j (1 : ℝ))) • f x + χ x • g j x) := by
  intro φ hφ hc v
  let d := fun (a : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) =>
    fderiv ℝ a x v
  have hd (a : EuclideanSpace ℝ (Fin n) → ℝ) (ha : ContDiff ℝ ∞ a) : Continuous (d a) :=
    (ha.continuous_fderiv (by simp)).clm_apply continuous_const
  have htest := hg (fun x => φ x * χ x) (hφ.mul hχ) hc.mul_right
    ((tsupport_mul_subset_right (f := φ) (g := χ)).trans hχU) v
  let A := fun x => (d φ x * χ x) • f x
  let B := fun x => (φ x * d χ x) • f x
  let C := fun x => (φ x * χ x) • ∑ j, v j • g j x
  have hiA : Integrable A := integrable_test_smul_on hf ((hd φ hφ).mul hχ.continuous)
    (hc.fderiv_apply ℝ v).mul_right
    ((tsupport_mul_subset_right (f := d φ) (g := χ)).trans hχU)
  have hiB : Integrable B := integrable_test_smul_on hf (hφ.continuous.mul (hd χ hχ)) hc.mul_right
    ((tsupport_mul_subset_right (f := φ) (g := d χ)).trans
      ((tsupport_fderiv_apply_subset ℝ _).trans hχU))
  have hsx (x : EuclideanSpace ℝ (Fin n)) :
      φ x • ∑ j, v j • (fderiv ℝ χ x (EuclideanSpace.single j (1 : ℝ)) • f x + χ x • g j x) =
        B x + C x := by
    simp only [B, C, d, smul_add, Finset.sum_add_distrib, smul_smul]
    have dir : fderiv ℝ χ x v = ∑ j, v j * fderiv ℝ χ x (EuclideanSpace.single j (1 : ℝ)) := by
      have hv : v = ∑ j, v j • EuclideanSpace.single j (1 : ℝ) := by
        simpa using ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v).symm
      conv_lhs => rw [hv, map_sum]
      simp only [map_smul, smul_eq_mul]
    rw [dir]
    simp only [Finset.mul_sum, Finset.sum_smul, Finset.smul_sum, smul_smul]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    ring
  have ht : ∫ x, A x + B x = -∫ x, C x := by
    convert htest using 1
    congr 1
    funext x
    rw [fderiv_fun_mul (hφ.differentiable (by simp) x) (hχ.differentiable (by simp) x)]
    simp [A, B, d, add_smul, add_comm, mul_comm]
  rw [integral_add hiA hiB] at ht
  have hsum : LocallyIntegrableOn (fun x => ∑ j, v j • g j x) U volume :=
    locallyIntegrableOn_sum Finset.univ (fun j _ => (hgi j).smul (v j))
  have hiC : Integrable C := integrable_test_smul_on hsum
    (hφ.continuous.mul hχ.continuous) hc.mul_right
    ((tsupport_mul_subset_right (f := φ) (g := χ)).trans hχU)
  have hl : (fun x => fderiv ℝ φ x v • χ x • f x) = A := by
    funext x
    exact smul_smul _ _ _
  rw [hl]
  simp_rw [hsx]
  rw [integral_add hiB hiC]
  rw [← add_eq_zero_iff_eq_neg] at ht ⊢
  rwa [← add_assoc]

private theorem invNorm_ball_bound {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
      [CompleteSpace K] {f : Phys → K} {g : Fin 3 → Phys → K},
      MemLp f 2 (volume.restrict (ball 0 s)) →
      (∀ j, MemLp (g j) 2 (volume.restrict (ball 0 s))) →
      WeakOn (ball 0 s) f g →
      MemLp (fun x => ‖x‖⁻¹ • f x) 2 (volume.restrict (ball 0 s)) ∧
      (∫ x in ball 0 s, ‖‖x‖⁻¹ • f x‖ ^ 2) ≤
        C * ((∫ x in ball 0 s, ‖f x‖ ^ 2) + ∑ j, ∫ x in ball 0 s, ‖g j x‖ ^ 2) := by
  let U := ball (0 : Phys) s
  let B : ContDiffBump (0 : Phys) := ⟨s / 2, 3 * s / 4, by linarith, by linarith⟩
  have hBU : tsupport (⇑B) ⊆ U := by
    rw [B.tsupport_eq]
    intro x hx
    have hx' := Metric.mem_closedBall.mp hx
    apply Metric.mem_ball.mpr
    dsimp [B] at hx'
    linarith
  have der_compact (j : Fin 3) :
      HasCompactSupport (fun x => fderiv ℝ (⇑B) x (EuclideanSpace.single j (1 : ℝ))) :=
    B.hasCompactSupport.fderiv_apply ℝ (EuclideanSpace.single j (1 : ℝ))
  have der_cont (j : Fin 3) :
      Continuous (fun x => fderiv ℝ (⇑B) x (EuclideanSpace.single j (1 : ℝ))) := by
    have hBs : ContDiff ℝ ∞ (⇑B) := B.contDiff
    exact ((hBs.fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiff_const (c := EuclideanSpace.single j (1 : ℝ)))).continuous
  have der_support (j : Fin 3) :
      tsupport (fun x => fderiv ℝ (⇑B) x (EuclideanSpace.single j (1 : ℝ))) ⊆ U :=
    (tsupport_fderiv_apply_subset ℝ _).trans hBU
  choose A hA using fun j => (der_compact j).exists_bound_of_continuous (der_cont j)
  have hA0 (j : Fin 3) : 0 ≤ A j := (norm_nonneg _).trans (hA j 0)
  refine ⟨16 * (∑ j, A j ^ 2) + 2 * (2 / s) ^ 2 + 16, by positivity, ?_⟩
  intro K _ _ _ f g hf hg weak
  let F := fun x => B x • f x
  let D := fun j x => fderiv ℝ (⇑B) x (EuclideanSpace.single j (1 : ℝ)) • f x + B x • g j x
  have mF : MemLp F 2 volume :=
    memLp_smul_of_compact_support measurableSet_ball hf B.continuous B.hasCompactSupport hBU
  have mder (j : Fin 3) :
      MemLp (fun x => fderiv ℝ (⇑B) x (EuclideanSpace.single j (1 : ℝ)) • f x) 2 volume :=
    memLp_smul_of_compact_support measurableSet_ball hf (der_cont j) (der_compact j) (der_support j)
  have mBg (j : Fin 3) : MemLp (fun x => B x • g j x) 2 volume :=
    memLp_smul_of_compact_support measurableSet_ball (hg j) B.continuous B.hasCompactSupport hBU
  have mD (j : Fin 3) : MemLp (D j) 2 volume := (mder j).add (mBg j)
  have wF : HasHilbertWeakGradientN F D :=
    weakOn_smul_global weak (memLp_locallyIntegrableOn hf)
      (fun j => memLp_locallyIntegrableOn (hg j)) B.contDiff B.hasCompactSupport hBU
  have hH := invNorm_memLp_and_integral mF mD wF
  let c := 2 / s
  let Q := fun x => ‖‖x‖⁻¹ • F x‖ + c * ‖f x‖
  have hQ : MemLp Q 2 (volume.restrict U) := by
    have h := (hH.1.norm.restrict U).add (hf.norm.const_mul c)
    apply h.ae_eq
    filter_upwards with x
    rfl
  have hc : 0 ≤ c := by positivity
  have hbound : ∀ᵐ x ∂volume.restrict U, ‖‖x‖⁻¹ • f x‖ ≤ Q x := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    by_cases hnear : ‖x‖ < s / 2
    · have hBx : B x = 1 := B.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hnear.le)
      have hFx : F x = f x := by simp [F, hBx]
      change ‖‖x‖⁻¹ • f x‖ ≤ ‖‖x‖⁻¹ • F x‖ + c * ‖f x‖
      rw [hFx]
      exact le_add_of_nonneg_right (by positivity)
    · have hxn : s / 2 ≤ ‖x‖ := le_of_not_gt hnear
      have hxpos : 0 < ‖x‖ := by linarith
      have hi : ‖x‖⁻¹ ≤ c := by
        dsimp [c]
        have hi' : ‖x‖⁻¹ ≤ (s / 2)⁻¹ := by gcongr
        rw [show (s / 2)⁻¹ = 2 / s by field_simp] at hi'
        exact hi'
      calc ‖‖x‖⁻¹ • f x‖ = ‖x‖⁻¹ * ‖f x‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
        _ ≤ c * ‖f x‖ := mul_le_mul_of_nonneg_right hi (norm_nonneg _)
        _ ≤ Q x := le_add_of_nonneg_left (norm_nonneg _)
  have hQnonneg (x : Phys) : 0 ≤ Q x := by dsimp [Q]; positivity
  have hm : MemLp (fun x => ‖x‖⁻¹ • f x) 2 (volume.restrict U) :=
    hQ.of_le (continuous_norm.measurable.inv.aestronglyMeasurable.smul hf.aestronglyMeasurable)
      (hbound.mono fun x hx => by rw [Real.norm_of_nonneg (hQnonneg x)]; exact hx)
  refine ⟨hm, ?_⟩
  have hInt0 : (∫ x in U, ‖‖x‖⁻¹ • f x‖ ^ 2) ≤ ∫ x in U, Q x ^ 2 := by
    have h := integral_mono_ae (hm.integrable_norm_pow (by norm_num))
      (hQ.norm.integrable_norm_pow (by norm_num)) (by
        filter_upwards [hbound] with x hx
        rw [norm_norm, Real.norm_of_nonneg (hQnonneg x)]
        have hnorm : 0 ≤ ‖‖x‖⁻¹ • f x‖ := norm_nonneg _
        nlinarith)
    simpa only [Real.norm_of_nonneg (hQnonneg _)] using h
  have hQadd : (∫ x in U, Q x ^ 2) ≤
      2 * (∫ x in U, ‖‖x‖⁻¹ • F x‖ ^ 2) + 2 * c ^ 2 * (∫ x in U, ‖f x‖ ^ 2) := by
    have h := integral_norm_sq_add_le (hH.1.norm.restrict U) (hf.norm.const_mul c)
    have he : (∫ x in U, (c * ‖f x‖) ^ 2) = c ^ 2 * ∫ x in U, ‖f x‖ ^ 2 := by
      simp_rw [mul_pow]
      rw [integral_const_mul]
    simpa only [Q, Pi.add_apply, norm_norm, Real.norm_of_nonneg
      (add_nonneg (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))),
      Real.norm_of_nonneg (mul_nonneg hc (norm_nonneg _)), smul_eq_mul, he, mul_assoc] using h
  have hFirst : (∫ x in U, ‖‖x‖⁻¹ • F x‖ ^ 2) ≤ ∫ x, ‖‖x‖⁻¹ • F x‖ ^ 2 :=
    setIntegral_le_integral (hH.1.integrable_norm_pow (by norm_num))
      (.of_forall fun _ => sq_nonneg _)
  have hDenergy (j : Fin 3) : (∫ x, ‖D j x‖ ^ 2) ≤
      2 * A j ^ 2 * (∫ x in U, ‖f x‖ ^ 2) + 2 * (∫ x in U, ‖g j x‖ ^ 2) := by
    have heq : (∫ x, ‖D j x‖ ^ 2) = ∫ x in U, ‖D j x‖ ^ 2 := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)]
      intro x hx
      have hxB : x ∉ tsupport (⇑B) := fun h => hx (hBU h)
      have hBx : B x = 0 := image_eq_zero_of_notMem_tsupport hxB
      have hdx : fderiv ℝ (⇑B) x (EuclideanSpace.single j (1 : ℝ)) = 0 := by
        rw [fderiv_of_notMem_tsupport ℝ hxB]
        rfl
      simp [D, hBx, hdx]
    rw [heq]
    have hadd := integral_norm_sq_add_le ((mder j).restrict U) ((mBg j).restrict U)
    have hder : (∫ x in U,
        ‖fderiv ℝ (⇑B) x (EuclideanSpace.single j (1 : ℝ)) • f x‖ ^ 2) ≤
        A j ^ 2 * ∫ x in U, ‖f x‖ ^ 2 := by
      apply integral_norm_sq_smul_le hf ((mder j).restrict U)
      filter_upwards with x
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hA j x) (norm_nonneg _)
    have hBg : (∫ x in U, ‖B x • g j x‖ ^ 2) ≤ ∫ x in U, ‖g j x‖ ^ 2 := by
      have h := integral_norm_sq_smul_le (M := 1) (hg j) ((mBg j).restrict U)
        (.of_forall fun x => by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg B.nonneg, one_mul]
          exact (mul_le_mul_of_nonneg_right B.le_one (norm_nonneg _)).trans_eq (one_mul _))
      simpa using h
    simpa only [mul_assoc] using hadd.trans (add_le_add
      (mul_le_mul_of_nonneg_left hder (by norm_num : (0 : ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left hBg (by norm_num : (0 : ℝ) ≤ 2)))
  have hsum : (∑ j, ∫ x, ‖D j x‖ ^ 2) ≤
      2 * (∑ j, A j ^ 2) * (∫ x in U, ‖f x‖ ^ 2) +
        2 * ∑ j, ∫ x in U, ‖g j x‖ ^ 2 := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hDenergy j)
    simpa only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc] using h
  have hE0 : 0 ≤ ∫ x in U, ‖f x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hEg : 0 ≤ ∑ j, ∫ x in U, ‖g j x‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  calc (∫ x in ball 0 s, ‖‖x‖⁻¹ • f x‖ ^ 2) = ∫ x in U, ‖‖x‖⁻¹ • f x‖ ^ 2 := rfl
    _ ≤ ∫ x in U, Q x ^ 2 := hInt0
    _ ≤ 2 * (∫ x in U, ‖‖x‖⁻¹ • F x‖ ^ 2) + 2 * c ^ 2 * (∫ x in U, ‖f x‖ ^ 2) := hQadd
    _ ≤ 2 * (∫ x, ‖‖x‖⁻¹ • F x‖ ^ 2) + 2 * c ^ 2 * (∫ x in U, ‖f x‖ ^ 2) := by gcongr
    _ ≤ 2 * (4 * ∑ j, ∫ x, ‖D j x‖ ^ 2) + 2 * c ^ 2 * (∫ x in U, ‖f x‖ ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left hH.2 (by norm_num : (0 : ℝ) ≤ 2)) (le_refl _)
    _ ≤ 2 * (4 * (2 * (∑ j, A j ^ 2) * (∫ x in U, ‖f x‖ ^ 2) +
          2 * ∑ j, ∫ x in U, ‖g j x‖ ^ 2)) + 2 * c ^ 2 * (∫ x in U, ‖f x‖ ^ 2) := by gcongr
    _ ≤ (16 * (∑ j, A j ^ 2) + 2 * c ^ 2 + 16) *
        ((∫ x in U, ‖f x‖ ^ 2) + ∑ j, ∫ x in U, ‖g j x‖ ^ 2) := by
      ring_nf
      nlinarith [hE0, hEg, mul_nonneg (show 0 ≤ ∑ j, A j ^ 2 by positivity) hEg]

private theorem cuspGaugeJet_energy_bounds {μ : Measure E}
    (g : E → ℝ) (d : Fin 3 → E → ℝ) (dd : Fin 3 → Fin 3 → E → ℝ)
    (ρ : E → ℝ) (ζ M : ℝ) (J : List (Fin 3) → E → H)
    (hM : 0 ≤ M)
    (hmJ : ∀ w, w.length ≤ 2 → MemLp (J w) 2 μ)
    (hmG : ∀ w, w.length ≤ 2 → MemLp (cuspGaugeJet g d dd ζ J w) 2 μ)
    (hgm : ∀ w, w.length ≤ 2 → MemLp (fun x => g x • J w x) 2 μ)
    (hdTop : ∀ i, MemLp (d i) ∞ μ)
    (hgBound : ∀ w, w.length ≤ 2 → ∀ᵐ x ∂μ, ‖g x • J w x‖ ≤ M * ‖J w x‖)
    (hd : ∀ i x, |d i x| ≤ 1)
    (hdd : ∀ i j x, |dd i j x| ≤ 2 * ρ x)
    (hρ : ∀ x, 0 ≤ ρ x)
    (hH : MemLp (fun x => ρ x • J [] x) 2 μ) :
    (∫ x, ‖cuspGaugeJet g d dd ζ J [] x‖ ^ 2 ∂μ) ≤
        M ^ 2 * ∫ x, ‖J [] x‖ ^ 2 ∂μ ∧
    (∀ i, (∫ x, ‖cuspGaugeJet g d dd ζ J [i] x‖ ^ 2 ∂μ) ≤
        2 * M ^ 2 * (∫ x, ‖J [i] x‖ ^ 2 ∂μ) +
          2 * M ^ 2 * ζ ^ 2 * (∫ x, ‖J [] x‖ ^ 2 ∂μ)) ∧
    (∀ i j, (∫ x, ‖cuspGaugeJet g d dd ζ J [i, j] x‖ ^ 2 ∂μ) ≤
        4 * M ^ 2 * (∫ x, ‖J [i, j] x‖ ^ 2 ∂μ) +
          4 * M ^ 2 * ζ ^ 2 * (∫ x, ‖J [j] x‖ ^ 2 ∂μ) +
          4 * M ^ 2 * ζ ^ 2 * (∫ x, ‖J [i] x‖ ^ 2 ∂μ) +
          32 * M ^ 2 * ζ ^ 2 * (∫ x, ‖ρ x • J [] x‖ ^ 2 ∂μ) +
          8 * M ^ 2 * ζ ^ 4 * (∫ x, ‖J [] x‖ ^ 2 ∂μ)) := by
  have gaugeEnergy (w : List (Fin 3)) (hw : w.length ≤ 2) :
      (∫ x, ‖g x • J w x‖ ^ 2 ∂μ) ≤ M ^ 2 * ∫ x, ‖J w x‖ ^ 2 ∂μ :=
    integral_norm_sq_smul_le (hmJ w hw) (hgm w hw) (hgBound w hw)
  have dirMem (i : Fin 3) (w : List (Fin 3)) (hw : w.length ≤ 2) :
      MemLp (fun x => (ζ * d i x) • (g x • J w x)) 2 μ :=
    ((hdTop i).const_mul ζ).smul (hgm w hw)
  have dirEnergy (i : Fin 3) (w : List (Fin 3)) (hw : w.length ≤ 2) :
      (∫ x, ‖(ζ * d i x) • (g x • J w x)‖ ^ 2 ∂μ) ≤
        ζ ^ 2 * M ^ 2 * ∫ x, ‖J w x‖ ^ 2 ∂μ := by
    have h := integral_norm_sq_smul_le (M := |ζ|)
      (hgm w hw) (dirMem i w hw) (.of_forall fun x => by
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        have hi := hd i x
        have hnonneg : 0 ≤ ‖g x • J w x‖ := norm_nonneg _
        calc |ζ| * |d i x| * ‖g x • J w x‖ ≤ |ζ| * 1 * ‖g x • J w x‖ := by
              apply mul_le_mul_of_nonneg_right _ hnonneg
              exact mul_le_mul_of_nonneg_left hi (abs_nonneg ζ)
          _ = |ζ| * ‖g x • J w x‖ := by ring)
    have h' := h.trans (mul_le_mul_of_nonneg_left (gaugeEnergy w hw) (sq_nonneg |ζ|))
    simpa only [sq_abs, mul_assoc, mul_comm, mul_left_comm] using h'
  refine ⟨?_, ?_, ?_⟩
  · simpa only [cuspGaugeJet_nil] using gaugeEnergy [] (by simp)
  · intro i
    have h := integral_norm_sq_add_le (hgm [i] (by simp)) (dirMem i [] (by simp))
    have hi := gaugeEnergy [i] (by simp)
    have h0 := dirEnergy i [] (by simp)
    simp only [cuspGaugeJet_one]
    nlinarith
  · intro i j
    let R := fun x => (ζ * dd j i x + ζ ^ 2 * d j x * d i x) • (g x • J [] x)
    have mA := hgm [i, j] (by simp)
    have mB := dirMem i [j] (by simp)
    have mC := dirMem j [i] (by simp)
    have mR : MemLp R 2 μ := by
      have hsub := (hmG [i, j] (by simp)).sub ((mA.add mB).add mC)
      apply hsub.ae_eq
      filter_upwards with x
      simp only [R, cuspGaugeJet_two, Pi.sub_apply, Pi.add_apply]
      module
    have hRbound : ∀ᵐ x ∂μ, ‖R x‖ ≤
        M * (2 * |ζ| * ‖ρ x • J [] x‖ + ζ ^ 2 * ‖J [] x‖) := by
      filter_upwards [hgBound [] (by simp)] with x hx
      have hc : |ζ * dd j i x + ζ ^ 2 * d j x * d i x| ≤
          2 * |ζ| * ρ x + ζ ^ 2 := by
        calc |ζ * dd j i x + ζ ^ 2 * d j x * d i x| ≤
            |ζ * dd j i x| + |ζ ^ 2 * d j x * d i x| := abs_add_le _ _
          _ = |ζ| * |dd j i x| + ζ ^ 2 * |d j x| * |d i x| := by
            simp only [abs_mul, abs_of_nonneg (sq_nonneg ζ)]
          _ ≤ |ζ| * (2 * ρ x) + ζ ^ 2 * 1 * 1 := by
            gcongr
            · exact hdd j i x
            · exact hd j x
            · exact hd i x
          _ = 2 * |ζ| * ρ x + ζ ^ 2 := by ring
      have hnorm : ‖ρ x • J [] x‖ = ρ x * ‖J [] x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρ x)]
      change ‖(ζ * dd j i x + ζ ^ 2 * d j x * d i x) • (g x • J [] x)‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs]
      have hmul := mul_le_mul hc hx (norm_nonneg _)
        (add_nonneg (mul_nonneg (by positivity) (hρ x)) (sq_nonneg ζ))
      calc |ζ * dd j i x + ζ ^ 2 * d j x * d i x| * ‖g x • J [] x‖ ≤
          (2 * |ζ| * ρ x + ζ ^ 2) * (M * ‖J [] x‖) := hmul
        _ = M * (2 * |ζ| * ‖ρ x • J [] x‖ + ζ ^ 2 * ‖J [] x‖) := by
          rw [hnorm]
          ring
    have iH : Integrable (fun x => 8 * M ^ 2 * ζ ^ 2 * ‖ρ x • J [] x‖ ^ 2) μ :=
      (hH.integrable_norm_pow (by norm_num)).const_mul _
    have i0 : Integrable (fun x => 2 * M ^ 2 * ζ ^ 4 * ‖J [] x‖ ^ 2) μ :=
      ((hmJ [] (by simp)).integrable_norm_pow (by norm_num)).const_mul _
    have hIntR : (∫ x, ‖R x‖ ^ 2 ∂μ) ≤
        8 * M ^ 2 * ζ ^ 2 * (∫ x, ‖ρ x • J [] x‖ ^ 2 ∂μ) +
          2 * M ^ 2 * ζ ^ 4 * (∫ x, ‖J [] x‖ ^ 2 ∂μ) := by
      have hpoint : ∀ᵐ x ∂μ, ‖R x‖ ^ 2 ≤
          8 * M ^ 2 * ζ ^ 2 * ‖ρ x • J [] x‖ ^ 2 +
            2 * M ^ 2 * ζ ^ 4 * ‖J [] x‖ ^ 2 := by
        filter_upwards [hRbound] with x hx
        have hnorm := norm_nonneg (R x)
        have h1 : 0 ≤ ‖ρ x • J [] x‖ := norm_nonneg _
        have h2 : 0 ≤ ‖J [] x‖ := norm_nonneg _
        have h3 : 0 ≤ M := hM
        have h4 : 0 ≤ |ζ| := abs_nonneg ζ
        have hsq : (2 * |ζ| * ‖ρ x • J [] x‖ + ζ ^ 2 * ‖J [] x‖) ^ 2 ≤
            2 * ((2 * |ζ| * ‖ρ x • J [] x‖) ^ 2 + (ζ ^ 2 * ‖J [] x‖) ^ 2) := by
          nlinarith [sq_nonneg (2 * |ζ| * ‖ρ x • J [] x‖ - ζ ^ 2 * ‖J [] x‖)]
        simp only [mul_pow, sq_abs] at hsq
        nlinarith
      have hle := integral_mono_ae (mR.integrable_norm_pow (by norm_num)) (iH.add i0) hpoint
      simp only [Pi.add_apply] at hle
      rw [integral_add iH i0, integral_const_mul, integral_const_mul] at hle
      exact hle
    have eG : cuspGaugeJet g d dd ζ J [i, j] = fun x =>
        ((g x • J [i, j] x + (ζ * d i x) • (g x • J [j] x)) +
          ((ζ * d j x) • (g x • J [i] x) + R x)) := by
      funext x
      simp only [R, cuspGaugeJet_two]
      abel
    rw [eG]
    have h := integral_norm_sq_add_le (mA.add mB) (mC.add mR)
    have h₁ := integral_norm_sq_add_le mA mB
    have h₂ := integral_norm_sq_add_le mC mR
    have hA := gaugeEnergy [i, j] (by simp)
    have hB := dirEnergy i [j] (by simp)
    have hC := dirEnergy j [i] (by simp)
    simp only [Pi.add_apply] at h h₁ h₂
    nlinarith

private def mixedSlab {n : ℕ} (L : Phys →L[ℝ] ℝ) (m : ℕ)
    (z : EuclideanSpace ℝ (Fin n) × Phys) : ℝ :=
  1 - slabBump (((m : ℝ) • L) z.2)

private theorem mixedSlab_smooth {n : ℕ} (L : Phys →L[ℝ] ℝ) (m : ℕ) :
    ContDiff ℝ ∞ (mixedSlab (n := n) L m) :=
  contDiff_const.sub (slabBump.contDiff.comp (((m : ℝ) • L).contDiff.comp contDiff_snd))

private theorem mixedSlab_zero_near {n : ℕ} (L : Phys →L[ℝ] ℝ) (m : ℕ)
    (X : EuclideanSpace ℝ (Fin n)) :
    mixedSlab L m =ᶠ[𝓝 (X, 0)] 0 := by
  let M := (m : ℝ) • L
  have h := slabBump.eventuallyEq_one_of_mem_ball (mem_ball_self slabBump.rIn_pos)
  have ht : Tendsto (fun z : EuclideanSpace ℝ (Fin n) × Phys => M z.2)
      (𝓝 (X, 0)) (𝓝 0) := by
    change Tendsto (M ∘ Prod.snd) (𝓝 (X, 0)) (𝓝 0)
    simpa only [Function.comp_apply, Prod.snd_zero, map_zero] using
      (M.continuous.comp continuous_snd).tendsto (X, 0)
  filter_upwards [ht.eventually h] with z hz
  change (slabBump : ℝ → ℝ) (M z.2) = 1 at hz
  change 1 - (slabBump : ℝ → ℝ) (M z.2) = 0
  rw [hz, sub_self]

private theorem mixedSlab_derivative {n : ℕ} (L : Phys →L[ℝ] ℝ) (m : ℕ)
    {v : Phys} (hv : L v = 0) (z : EuclideanSpace ℝ (Fin n) × Phys) :
    fderiv ℝ (mixedSlab L m) z (0, v) = 0 := by
  letI : ContinuousSMul ℝ (EuclideanSpace ℝ (Fin n) × Phys) := Prod.continuousSMul
  let M := (m : ℝ) • L
  have hM : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) × Phys => M z.2)
      (M.comp (ContinuousLinearMap.snd ℝ _ _)) z :=
    M.hasFDerivAt.comp z hasFDerivAt_snd
  have h := (hasFDerivAt_const (1 : ℝ) z).sub
    (((slabBump.contDiff : ContDiff ℝ ∞ (slabBump : ℝ → ℝ)).differentiable
      (by simp)).differentiableAt.hasFDerivAt.comp z hM)
  change (fderiv ℝ ((fun _ : EuclideanSpace ℝ (Fin n) × Phys => (1 : ℝ)) -
    (slabBump : ℝ → ℝ) ∘ (fun z => M z.2)) z) (0, v) = 0
  rw [h.fderiv]
  simp [M, hv]

private theorem mixedSlab_integral_tendsto {n : ℕ} (L : Phys →L[ℝ] ℝ)
    (hL : L.toLinearMap ≠ 0) {u : EuclideanSpace ℝ (Fin n) × Phys → H}
    (hu : Integrable u) :
    Tendsto (fun m => ∫ z, mixedSlab L m z • u z) atTop (𝓝 (∫ z, u z)) := by
  have hnullY : (volume : Measure Phys) (LinearMap.ker L.toLinearMap) = 0 :=
    Measure.addHaar_submodule volume L.toLinearMap.ker (LinearMap.ker_eq_top.not.mpr hL)
  have hnull : (volume : Measure (EuclideanSpace ℝ (Fin n) × Phys))
      {z | L z.2 = 0} = 0 := by
    have heq : {z : EuclideanSpace ℝ (Fin n) × Phys | L z.2 = 0} =
        Set.univ ×ˢ LinearMap.ker L.toLinearMap := by ext z; simp
    rw [Measure.volume_eq_prod, heq]
    simp [hnullY]
  apply tendsto_integral_of_dominated_convergence (fun z => ‖u z‖)
    (fun m => (mixedSlab_smooth L m).continuous.aestronglyMeasurable.smul hu.aestronglyMeasurable)
    hu.norm
  · intro m
    apply ae_of_all
    intro z
    change ‖mixedSlab L m z • u z‖ ≤ ‖u z‖
    rw [norm_smul, Real.norm_eq_abs, mixedSlab,
      abs_of_nonneg (sub_nonneg.mpr slabBump.le_one)]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ slabBump.nonneg)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with z hz
    have hz' : L z.2 ≠ 0 := hz
    apply tendsto_const_nhds.congr'
    obtain ⟨N, hN⟩ := exists_nat_ge (2 / |L z.2|)
    filter_upwards [eventually_ge_atTop N] with m hm
    have hb : slabBump.rOut ≤ dist (((m : ℝ) • L) z.2) 0 := by
      change (2 : ℝ) ≤ dist ((m : ℝ) * L z.2) 0
      rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact (div_le_iff₀ (abs_pos.mpr hz')).mp (hN.trans (by exact_mod_cast hm))
    change u z = (1 - slabBump (((m : ℝ) • L) z.2)) • u z
    rw [slabBump.zero_of_le_dist hb, sub_zero, one_smul]

private theorem mixedWeakY_of_offZero {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × Phys → H}
    {g : Fin 3 → EuclideanSpace ℝ (Fin n) × Phys → H}
    (hf : MemLp f 2 volume) (hg : ∀ j, MemLp (g j) 2 volume)
    (hweak : ∀ φ : EuclideanSpace ℝ (Fin n) × Phys → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ z ∈ tsupport φ, z.2 ≠ 0) →
      ∀ v, (∫ z, fderiv ℝ φ z (0, v) • f z) =
        -∫ z, φ z • ∑ j, v j • g j z) : HasMixedWeakGradientY f g := by
  intro φ hd hc v
  letI : ContinuousSMul ℝ (EuclideanSpace ℝ (Fin n) × Phys) := Prod.continuousSMul
  let p := ℝ ∙ v
  have hp : p < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro he
    have hdim : finrank ℝ p ≤ 1 := (finrank_span_le_card ({v} : Set Phys)).trans (by simp)
    rw [he, finrank_top] at hdim
    simp only [finrank_euclideanSpace_fin] at hdim
    omega
  obtain ⟨l, hne, hker⟩ := p.exists_le_ker_of_lt_top hp
  let L := LinearMap.toContinuousLinearMap l
  have hv : L v = 0 := hker (Submodule.subset_span (Set.mem_singleton v))
  let D (z : EuclideanSpace ℝ (Fin n) × Phys) := fderiv ℝ φ z (0, v)
  let C (m : ℕ) (z : EuclideanSpace ℝ (Fin n) × Phys) := mixedSlab L m z * φ z
  have hD : Integrable (fun z => D z • f z) :=
    (hf.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      ((ContinuousLinearMap.apply ℝ ℝ _).continuous.comp (hd.continuous_fderiv (by simp)))
      (hc.fderiv_apply ℝ (0, v))
  have hg' : MemLp (fun z => ∑ j, v j • g j z) 2 volume :=
    memLp_finsetSum _ (fun j _ => (hg j).const_smul (v j))
  have hG : Integrable (fun z => φ z • ∑ j, v j • g j z) :=
    (hg'.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hd.continuous hc
  have hcut (m : ℕ) : (∫ z, mixedSlab L m z • (D z • f z)) =
      -∫ z, mixedSlab L m z • (φ z • ∑ j, v j • g j z) := by
    have haway : ∀ z ∈ tsupport (C m), z.2 ≠ 0 := by
      intro z hz hzero
      have hev : C m =ᶠ[𝓝 z] 0 := by
        have hz' : z = (z.1, 0) := by apply Prod.ext <;> simp [hzero]
        rw [hz']
        filter_upwards [mixedSlab_zero_near L m z.1] with y hy
        simp [C, hy]
      exact (notMem_tsupport_iff_eventuallyEq.mpr hev) hz
    have hw := hweak (C m) ((mixedSlab_smooth L m).mul hd) hc.mul_left haway v
    have hder (z : EuclideanSpace ℝ (Fin n) × Phys) :
        fderiv ℝ (C m) z (0, v) = mixedSlab L m z * D z := by
      have h := (((mixedSlab_smooth L m).differentiable (by simp)).differentiableAt.hasFDerivAt).mul
        ((hd.differentiable (by simp)).differentiableAt (x := z)).hasFDerivAt
      rw [show fderiv ℝ (C m) z = _ from h.fderiv]
      simp [mixedSlab_derivative L m hv, D]
    simpa only [hder, C, mul_smul] using hw
  exact tendsto_nhds_unique (mixedSlab_integral_tendsto L hne hD)
    ((mixedSlab_integral_tendsto L hne hG).neg.congr (fun m => (hcut m).symm))

private theorem mixedWeakY_smooth_smul {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × Phys → H}
    {g : Fin 3 → EuclideanSpace ℝ (Fin n) × Phys → H}
    (hg : HasMixedWeakGradientY f g) (hf : LocallyIntegrable f volume)
    (hgi : ∀ j, LocallyIntegrable (g j) volume) {χ : Phys → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    HasMixedWeakGradientY (fun z => χ z.2 • f z) (fun j z =>
      fderiv ℝ χ z.2 (EuclideanSpace.single j (1 : ℝ)) • f z + χ z.2 • g j z) := by
  intro φ hφ hc v
  letI : ContinuousSMul ℝ (EuclideanSpace ℝ (Fin n) × Phys) := Prod.continuousSMul
  have hχz (z : EuclideanSpace ℝ (Fin n) × Phys) : DifferentiableAt ℝ (fun z => χ z.2) z :=
    (hχ.differentiable (by simp) z.2).comp z (differentiableAt_snd)
  have htest := hg (fun z => φ z * χ z.2) (hφ.mul (hχ.comp contDiff_snd)) hc.mul_right v
  let A := fun z => (fderiv ℝ φ z (0, v) * χ z.2) • f z
  let B := fun z => (φ z * fderiv ℝ χ z.2 v) • f z
  let C := fun z => (φ z * χ z.2) • ∑ j, v j • g j z
  have hiA : Integrable A := hf.integrable_smul_left_of_hasCompactSupport
    (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).mul
      (hχ.continuous.comp continuous_snd)) (hc.fderiv_apply ℝ (0, v)).mul_right
  have hiB : Integrable B := hf.integrable_smul_left_of_hasCompactSupport
    (hφ.continuous.mul (((hχ.continuous_fderiv (by simp)).clm_apply continuous_const).comp
      continuous_snd)) hc.mul_right
  have ht : ∫ z, A z + B z = -∫ z, C z := by
    convert htest using 1
    congr 1
    funext z
    have hmul := fderiv_fun_mul (hφ.differentiable (by simp) z) (hχz z)
    have hcomp : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) × Phys => χ z.2) z (0, v) =
        fderiv ℝ χ z.2 v := by
      have h := (hχ.differentiable (by simp) z.2).hasFDerivAt.comp z hasFDerivAt_snd
      change fderiv ℝ (χ ∘ Prod.snd) z (0, v) = fderiv ℝ χ z.2 v
      rw [h.fderiv]
      rfl
    rw [hmul]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [hcomp]
    simp [A, B, add_smul, add_comm, mul_comm]
  rw [integral_add hiA hiB] at ht
  have hsx (z : EuclideanSpace ℝ (Fin n) × Phys) :
      φ z • ∑ j, v j • (fderiv ℝ χ z.2 (EuclideanSpace.single j (1 : ℝ)) • f z + χ z.2 • g j z) =
        B z + C z := by
    simp only [B, C, smul_add, Finset.sum_add_distrib, smul_smul]
    have dir : fderiv ℝ χ z.2 v = ∑ j, v j * fderiv ℝ χ z.2 (EuclideanSpace.single j (1 : ℝ)) := by
      have hv : v = ∑ j, v j • EuclideanSpace.single j (1 : ℝ) := by
        simpa using ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v).symm
      conv_lhs => rw [hv, map_sum]
      simp only [map_smul, smul_eq_mul]
    rw [dir]
    simp only [Finset.mul_sum, Finset.sum_smul, Finset.smul_sum, smul_smul]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    ring
  have hsum : LocallyIntegrable (fun z => ∑ j, v j • g j z) volume := by
    apply locallyIntegrable_finsetSum
    exact fun j _ => (hgi j).smul _
  have hiC : Integrable C := hsum.integrable_smul_left_of_hasCompactSupport
    (hφ.continuous.mul (hχ.continuous.comp continuous_snd)) hc.mul_right
  have hl : (fun z => fderiv ℝ φ z (0, v) • χ z.2 • f z) = A := by
    funext z
    exact smul_smul _ _ _
  rw [hl]
  simp_rw [hsx]
  rw [integral_add hiB hiC]
  rw [← add_eq_zero_iff_eq_neg] at ht ⊢
  rwa [← add_assoc]

private theorem mixed_smooth_multiplier_on_test {n : ℕ} (m : Phys → ℝ)
    (hm : ∀ x ≠ 0, ContDiffAt ℝ ∞ m x) {φ : EuclideanSpace ℝ (Fin n) × Phys → ℝ}
    (hc : HasCompactSupport φ) (away : ∀ z ∈ tsupport φ, z.2 ≠ 0) :
    ∃ g : Phys → ℝ, ContDiff ℝ ∞ g ∧ ∀ z ∈ tsupport φ, g =ᶠ[𝓝 z.2] m := by
  have hcompact : IsCompact (Prod.snd '' tsupport φ) := hc.isCompact.image continuous_snd
  have h0 : (0 : Phys) ∉ Prod.snd '' tsupport φ := by
    rintro ⟨z, hz, he⟩
    exact away z hz he
  obtain ⟨a, pa, ball⟩ := Metric.mem_nhds_iff.mp (hcompact.isClosed.isOpen_compl.mem_nhds h0)
  let B : ContDiffBump (0 : Phys) := {
    rIn := a / 4, rOut := a / 2, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  let g (x : Phys) := (1 - B x) * m x
  refine ⟨g, contDiff_iff_contDiffAt.mpr (fun x => ?_), ?_⟩
  · by_cases h : x = 0
    · subst x
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [B.eventuallyEq_one] with x hx
      simp [g, hx]
    exact ((contDiff_const.sub B.contDiff).contDiffAt).mul (hm x h)
  · intro z hz
    have outside : z.2 ∉ tsupport (⇑B) := by
      rw [B.tsupport_eq]
      intro h
      have dist := Metric.mem_closedBall.mp h
      apply ball (Metric.mem_ball.mpr (dist.trans_lt (show B.rOut < a by dsimp [B]; linarith)))
      exact ⟨z, hz, rfl⟩
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp outside] with t ht
    simp [g, ht]

private theorem mixedWeakY_smul_off_pole {n : ℕ} (m : Phys → ℝ)
    (smoothM : ∀ x ≠ 0, ContDiffAt ℝ ∞ m x) {dm : Fin 3 → Phys → ℝ}
    (partialM : ∀ x ≠ 0, ∀ i, fderiv ℝ m x (EuclideanSpace.single i 1) = dm i x)
    {f : EuclideanSpace ℝ (Fin n) × Phys → H}
    {df : Fin 3 → EuclideanSpace ℝ (Fin n) × Phys → H}
    (mf : MemLp f 2 volume) (mdf : ∀ i, MemLp (df i) 2 volume)
    (weak : HasMixedWeakGradientY f df)
    (mv : MemLp (fun z => m z.2 • f z) 2 volume)
    (md : ∀ i, MemLp (fun z => dm i z.2 • f z + m z.2 • df i z) 2 volume) :
    HasMixedWeakGradientY (fun z => m z.2 • f z)
      (fun i z => dm i z.2 • f z + m z.2 • df i z) := by
  apply mixedWeakY_of_offZero mv md
  intro φ smooth compact away v
  obtain ⟨g, sg, agree⟩ := mixed_smooth_multiplier_on_test m smoothM compact away
  have hw := mixedWeakY_smooth_smul weak (mf.locallyIntegrable (by norm_num))
    (fun i => (mdf i).locallyIntegrable (by norm_num)) sg φ smooth compact v
  convert hw using 1
  · apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro z
    change fderiv ℝ φ z (0, v) • m z.2 • f z = fderiv ℝ φ z (0, v) • g z.2 • f z
    by_cases h : z ∈ tsupport φ
    · rw [(agree z h).self_of_nhds]
    simp [fderiv_of_notMem_tsupport ℝ h]
  · congr 1
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro z
    by_cases h : z ∈ tsupport φ
    · have hx : z.2 ≠ 0 := away z h
      have eqn := (agree z h).self_of_nhds
      have df' := (agree z h).fderiv_eq (𝕜 := ℝ)
      simp only [df', eqn, partialM z.2 hx]
    simp only [image_eq_zero_of_notMem_tsupport h, zero_smul]

private theorem cuspDirection_prod_top {n : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin n) × Phys)]
    [BorelSpace (EuclideanSpace ℝ (Fin n) × Phys)]
    {μ : Measure (EuclideanSpace ℝ (Fin n) × Phys)} (i : Fin 3) :
    MemLp (fun z => cuspDirection i z.2) ∞ μ := by
  have m : Measurable (fun z : EuclideanSpace ℝ (Fin n) × Phys => z.2 i / ‖z.2‖) :=
    ((EuclideanSpace.proj i : Phys →L[ℝ] ℝ).continuous.measurable.comp continuous_snd.measurable).div
      (continuous_norm.measurable.comp continuous_snd.measurable)
  refine memLp_top_of_bound m.aestronglyMeasurable 1 (.of_forall fun z => ?_)
  change ‖z.2 i / ‖z.2‖‖ ≤ 1
  rw [Real.norm_eq_abs, abs_div, abs_norm]
  by_cases h : z.2 = 0
  · simp [h]
  exact (div_le_one (norm_pos_iff.mpr h)).mpr (PiLp.norm_apply_le z.2 i)

private theorem cuspGauge_memLp_mixed {n : ℕ} (ζ s : ℝ)
    {f : EuclideanSpace ℝ (Fin n) × Phys → H} (hf : MemLp f 2 volume)
    (support : ∀ᵐ z ∂volume, s < ‖z.2‖ → f z = 0) :
    MemLp (fun z => cuspGauge ζ z.2 • f z) 2 volume := by
  let C := Real.exp (|ζ| * s)
  have cg : Continuous (fun z : EuclideanSpace ℝ (Fin n) × Phys => cuspGauge ζ z.2) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_norm.comp continuous_snd))
  apply hf.of_le_mul (c := C) (cg.aestronglyMeasurable.smul hf.aestronglyMeasurable)
  filter_upwards [support] with z hz
  change ‖cuspGauge ζ z.2 • f z‖ ≤ C * ‖f z‖
  rw [norm_smul, Real.norm_eq_abs]
  change |Real.exp (ζ * ‖z.2‖)| * ‖f z‖ ≤ C * ‖f z‖
  rw [abs_of_pos (Real.exp_pos _)]
  by_cases h : s < ‖z.2‖
  · simp [hz h]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  have hle : ‖z.2‖ ≤ s := le_of_not_gt h
  exact (mul_le_mul_of_nonneg_right (le_abs_self ζ) (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left hle (abs_nonneg ζ))

private theorem cuspGauge_mixedWeakY {n : ℕ} (ζ : ℝ)
    {f : EuclideanSpace ℝ (Fin n) × Phys → H}
    {df : Fin 3 → EuclideanSpace ℝ (Fin n) × Phys → H}
    (mf : MemLp f 2 volume) (mdf : ∀ i, MemLp (df i) 2 volume)
    (weak : HasMixedWeakGradientY f df)
    (ef : MemLp (fun z => cuspGauge ζ z.2 • f z) 2 volume)
    (edf : ∀ i, MemLp (fun z => cuspGauge ζ z.2 • df i z) 2 volume) :
    let D := fun i z => (ζ * cuspDirection i z.2) • (cuspGauge ζ z.2 • f z) +
      cuspGauge ζ z.2 • df i z
    (∀ i, MemLp (D i) 2 volume) ∧ HasMixedWeakGradientY (fun z => cuspGauge ζ z.2 • f z) D := by
  intro D
  have mD (i : Fin 3) : MemLp (D i) 2 volume :=
    (((cuspDirection_prod_top i).const_mul ζ).smul ef).add (edf i)
  refine ⟨mD, ?_⟩
  have eqn := mixedWeakY_smul_off_pole (cuspGauge ζ)
    (fun x h => (contDiffAt_const.mul (contDiffAt_id.norm ℝ h)).exp)
    (fun x hx i => gauge_partial ζ hx i) mf mdf weak ef (fun i => by
      simpa only [D, smul_smul] using mD i)
  simpa only [D, smul_smul] using eqn

private theorem cuspDirection_mixedWeakY {n : ℕ} (i : Fin 3)
    {f : EuclideanSpace ℝ (Fin n) × Phys → H}
    {df : Fin 3 → EuclideanSpace ℝ (Fin n) × Phys → H}
    (mf : MemLp f 2 volume) (mdf : ∀ j, MemLp (df j) 2 volume)
    (weak : HasMixedWeakGradientY f df)
    (hardy : MemLp (fun z => ‖z.2‖⁻¹ • f z) 2 volume) :
    let D := fun j z => cuspDirectionDerivative i j z.2 • f z +
      cuspDirection i z.2 • df j z
    (∀ j, MemLp (D j) 2 volume) ∧
      HasMixedWeakGradientY (fun z => cuspDirection i z.2 • f z) D := by
  intro D
  have mD (j : Fin 3) : MemLp (D j) 2 volume := by
    let C := fun z : EuclideanSpace ℝ (Fin n) × Phys =>
      (if i = j then (1 : ℝ) else 0) - cuspDirection i z.2 * cuspDirection j z.2
    have mC : MemLp C ∞ volume := (memLp_top_const (μ := volume) _).sub
      ((cuspDirection_prod_top i).mul (cuspDirection_prod_top j))
    have h := (mC.smul (r := 2) hardy).add ((cuspDirection_prod_top i).smul (r := 2) (mdf j))
    change MemLp (fun z => C z • (‖z.2‖⁻¹ • f z) + cuspDirection i z.2 • df j z) 2 volume at h
    simpa only [D, cuspDirectionDerivative, div_eq_mul_inv, C, smul_smul] using h
  refine ⟨mD, mixedWeakY_smul_off_pole (cuspDirection i)
    (fun x hx => ?_) (fun _ hx j => cuspDirection_partial i j hx)
    mf mdf weak ((cuspDirection_prod_top i).smul mf) mD⟩
  exact (EuclideanSpace.proj i : Phys →L[ℝ] ℝ).contDiff.contDiffAt.div
    (contDiffAt_id.norm ℝ hx) (norm_ne_zero_iff.mpr hx)

private theorem mixedSlab_derivative_X {n : ℕ} (L : Phys →L[ℝ] ℝ) (m : ℕ)
    (z : EuclideanSpace ℝ (Fin n) × Phys) (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (mixedSlab L m) z (v, 0) = 0 := by
  letI : ContinuousSMul ℝ (EuclideanSpace ℝ (Fin n) × Phys) := Prod.continuousSMul
  let M := (m : ℝ) • L
  have hM : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) × Phys => M z.2)
      (M.comp (ContinuousLinearMap.snd ℝ _ _)) z := M.hasFDerivAt.comp z hasFDerivAt_snd
  have h := (hasFDerivAt_const (1 : ℝ) z).sub
    (((slabBump.contDiff : ContDiff ℝ ∞ (slabBump : ℝ → ℝ)).differentiable
      (by simp)).differentiableAt.hasFDerivAt.comp z hM)
  change (fderiv ℝ ((fun _ : EuclideanSpace ℝ (Fin n) × Phys => (1 : ℝ)) -
    (slabBump : ℝ → ℝ) ∘ (fun z => M z.2)) z) (v, 0) = 0
  rw [h.fderiv]
  simp

private theorem mixedWeakX_of_offZero {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × Phys → H}
    {g : Fin n → EuclideanSpace ℝ (Fin n) × Phys → H}
    (hf : MemLp f 2 volume) (hg : ∀ j, MemLp (g j) 2 volume)
    (hweak : ∀ φ : EuclideanSpace ℝ (Fin n) × Phys → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ z ∈ tsupport φ, z.2 ≠ 0) →
      ∀ v, (∫ z, fderiv ℝ φ z (v, 0) • f z) =
        -∫ z, φ z • ∑ j, v j • g j z) : HasMixedWeakGradientX f g := by
  intro φ hd hc v
  letI : ContinuousSMul ℝ (EuclideanSpace ℝ (Fin n) × Phys) := Prod.continuousSMul
  let L : Phys →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hL : L.toLinearMap ≠ 0 := by
    intro h
    have h0 := LinearMap.congr_fun h (EuclideanSpace.single 0 (1 : ℝ))
    simp [L] at h0
  let D (z : EuclideanSpace ℝ (Fin n) × Phys) := fderiv ℝ φ z (v, 0)
  let C (m : ℕ) (z : EuclideanSpace ℝ (Fin n) × Phys) := mixedSlab L m z * φ z
  have hD : Integrable (fun z => D z • f z) :=
    (hf.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      ((ContinuousLinearMap.apply ℝ ℝ _).continuous.comp (hd.continuous_fderiv (by simp)))
      (hc.fderiv_apply ℝ (v, 0))
  have hg' : MemLp (fun z => ∑ j, v j • g j z) 2 volume :=
    memLp_finsetSum _ (fun j _ => (hg j).const_smul (v j))
  have hG : Integrable (fun z => φ z • ∑ j, v j • g j z) :=
    (hg'.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hd.continuous hc
  have hcut (m : ℕ) : (∫ z, mixedSlab L m z • (D z • f z)) =
      -∫ z, mixedSlab L m z • (φ z • ∑ j, v j • g j z) := by
    have haway : ∀ z ∈ tsupport (C m), z.2 ≠ 0 := by
      intro z hz hzero
      have hev : C m =ᶠ[𝓝 z] 0 := by
        have hz' : z = (z.1, 0) := by apply Prod.ext <;> simp [hzero]
        rw [hz']
        filter_upwards [mixedSlab_zero_near L m z.1] with y hy
        simp [C, hy]
      exact (notMem_tsupport_iff_eventuallyEq.mpr hev) hz
    have hw := hweak (C m) ((mixedSlab_smooth L m).mul hd) hc.mul_left haway v
    have hder (z : EuclideanSpace ℝ (Fin n) × Phys) :
        fderiv ℝ (C m) z (v, 0) = mixedSlab L m z * D z := by
      have h := (((mixedSlab_smooth L m).differentiable (by simp)).differentiableAt.hasFDerivAt).mul
        ((hd.differentiable (by simp)).differentiableAt (x := z)).hasFDerivAt
      rw [show fderiv ℝ (C m) z = _ from h.fderiv]
      simp [mixedSlab_derivative_X, D]
    simpa only [hder, C, mul_smul] using hw
  exact tendsto_nhds_unique (mixedSlab_integral_tendsto L hL hD)
    ((mixedSlab_integral_tendsto L hL hG).neg.congr (fun m => (hcut m).symm))

private theorem mixedWeakX_smulY {n : ℕ} (a : Phys → ℝ)
    (smoothA : ∀ x ≠ 0, ContDiffAt ℝ ∞ a x)
    {f : EuclideanSpace ℝ (Fin n) × Phys → H}
    {g : Fin n → EuclideanSpace ℝ (Fin n) × Phys → H}
    (mf : MemLp (fun z => a z.2 • f z) 2 volume)
    (mg : ∀ j, MemLp (fun z => a z.2 • g j z) 2 volume)
    (hw : HasMixedWeakGradientX f g) : HasMixedWeakGradientX (fun z => a z.2 • f z)
      (fun j z => a z.2 • g j z) := by
  letI : ContinuousSMul ℝ (EuclideanSpace ℝ (Fin n) × Phys) := Prod.continuousSMul
  apply mixedWeakX_of_offZero mf mg
  intro φ hφ hc away v
  obtain ⟨b, sb, agree⟩ := mixed_smooth_multiplier_on_test a smoothA hc away
  have h := hw (fun z => φ z * b z.2) (hφ.mul (sb.comp contDiff_snd)) hc.mul_right v
  have hd (z : EuclideanSpace ℝ (Fin n) × Phys) :
      fderiv ℝ (fun z => φ z * b z.2) z (v, 0) = b z.2 * fderiv ℝ φ z (v, 0) := by
    have hb : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) × Phys => b z.2)
        ((fderiv ℝ b z.2).comp (ContinuousLinearMap.snd ℝ _ _)) z :=
      (sb.differentiable (by simp) z.2).hasFDerivAt.comp z hasFDerivAt_snd
    have hmul := (hφ.differentiable (by simp) z).hasFDerivAt.mul hb
    rw [show fderiv ℝ (fun z => φ z * b z.2) z = _ from hmul.fderiv]
    simp
  simp only [hd] at h
  convert h using 1
  · apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ tsupport φ
    · rw [(agree z hz).self_of_nhds]
      module
    · simp [fderiv_of_notMem_tsupport ℝ hz, image_eq_zero_of_notMem_tsupport hz]
  · congr 1
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ tsupport φ
    · rw [(agree z hz).self_of_nhds]
      let w : Fin n → H := fun j => g j z
      change φ z • ∑ j, v j • a z.2 • w j = (φ z * a z.2) • ∑ j, v j • w j
      rw [Finset.smul_sum, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [smul_smul]
      congr 1
      ring
    · simp [image_eq_zero_of_notMem_tsupport hz]

private theorem cuspGauge_contDiffAt {n : ℕ} (ζ : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (cuspGauge ζ) x :=
  (contDiffAt_const.mul (contDiffAt_id.norm ℝ hx)).exp

private theorem cuspDirection_contDiffAt {n : ℕ} (i : Fin n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) : ContDiffAt ℝ ∞ (cuspDirection i) x :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.contDiffAt.div
    (contDiffAt_id.norm ℝ hx) (norm_ne_zero_iff.mpr hx)

private theorem cuspDirectionDerivative_contDiffAt {n : ℕ} (i j : Fin n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (cuspDirectionDerivative i j) x := by
  exact (contDiffAt_const.sub ((cuspDirection_contDiffAt i hx).mul
    (cuspDirection_contDiffAt j hx))).div (contDiffAt_id.norm ℝ hx) (norm_ne_zero_iff.mpr hx)

private theorem mixed_cuspGaugeJet [CompleteSpace H] {n a : ℕ} (ζ s : ℝ) (hs : 0 < s)
    (U : List (Fin n) → List (Fin 3) → EuclideanSpace ℝ (Fin n) × Phys → H)
    (hU : IsMixedSobolevJet a 2 U)
    (support : ∀ w v, w.length ≤ a → v.length ≤ 2 →
      ∀ᵐ z ∂volume, s < ‖z.2‖ → U w v z = 0)
    (hardy : ∀ w, w.length ≤ a → MemLp (fun z => ‖z.2‖⁻¹ • U w [] z) 2 volume) :
    IsMixedSobolevJet a 2 (fun w v z =>
      cuspGaugeJet (fun z : EuclideanSpace ℝ (Fin n) × Phys => cuspGauge ζ z.2)
        (fun (i : Fin 3) (z : EuclideanSpace ℝ (Fin n) × Phys) => cuspDirection i z.2)
        (fun (i j : Fin 3) (z : EuclideanSpace ℝ (Fin n) × Phys) => cuspDirectionDerivative i j z.2)
        ζ (fun v z => U w v z) v z) := by
  letI : MeasurableSpace (EuclideanSpace ℝ (Fin n) × Phys) :=
    Measure.prod.measureSpace.toMeasurableSpace
  let g : EuclideanSpace ℝ (Fin n) × Phys → ℝ := fun z => cuspGauge ζ z.2
  let d : Fin 3 → EuclideanSpace ℝ (Fin n) × Phys → ℝ := fun i z => cuspDirection i z.2
  let dd : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin n) × Phys → ℝ :=
    fun i j z => cuspDirectionDerivative i j z.2
  let G := fun w v z => cuspGaugeJet g d dd ζ (fun v z => U w v z) v z
  have gm (w : List (Fin n)) (v : List (Fin 3)) (hw : w.length ≤ a) (hv : v.length ≤ 2) :
      MemLp (fun z => g z • U w v z) 2 volume :=
    cuspGauge_memLp_mixed ζ s (hU.memLp w v hw hv) (support w v hw hv)
  have h0raw (w : List (Fin n)) (hw : w.length ≤ a) := cuspGauge_mixedWeakY ζ
    (hU.memLp w [] hw (by simp)) (fun i => hU.memLp w [i] hw (by simp))
    (hU.weakY w [] hw (by simp)) (gm w [] hw (by simp)) (fun i => gm w [i] hw (by simp))
  have h0 (w : List (Fin n)) (hw : w.length ≤ a) :
      (∀ i, MemLp (G w [i]) 2 volume) ∧ HasMixedWeakGradientY (G w []) (fun i => G w [i]) := by
    constructor
    · intro i
      apply (h0raw w hw).1 i |>.ae_eq
      filter_upwards with z
      simp only [G, g, d, cuspGaugeJet_nil, cuspGaugeJet_one]
      module
    · have he : (fun i => G w [i]) = fun i z =>
          (ζ * d i z) • (g z • U w [] z) + g z • U w [i] z := by
        funext i z
        simp only [G, cuspGaugeJet_nil, cuspGaugeJet_one]
        module
      change HasMixedWeakGradientY (fun z => g z • U w [] z) (fun i => G w [i])
      rw [he]
      exact (h0raw w hw).2
  have ghardy (w : List (Fin n)) (hw : w.length ≤ a) :
      MemLp (fun z => g z • ‖z.2‖⁻¹ • U w [] z) 2 volume :=
    cuspGauge_memLp_mixed ζ s (hardy w hw) (by
      filter_upwards [support w [] hw (by simp)] with z hz hs'
      simp [hz hs'])
  have hdir (w : List (Fin n)) (j : Fin 3) (hw : w.length ≤ a) := by
    have gh' : MemLp (fun z => ‖z.2‖⁻¹ • G w [] z) 2 volume := by
      apply (ghardy w hw).ae_eq
      filter_upwards with z
      simp only [G, g, cuspGaugeJet_nil]
      exact smul_comm _ _ _
    exact cuspDirection_mixedWeakY j (gm w [] hw (by simp)) (h0 w hw).1 (h0 w hw).2 gh'
  have ddMem (w : List (Fin n)) (i j : Fin 3) (hw : w.length ≤ a) :
      MemLp (fun z => dd j i z • G w [] z) 2 volume := by
    let C := fun z : EuclideanSpace ℝ (Fin n) × Phys =>
      (if j = i then (1 : ℝ) else 0) - cuspDirection j z.2 * cuspDirection i z.2
    have mC : MemLp C ∞ volume := (memLp_top_const (μ := volume) _).sub
      ((cuspDirection_prod_top j).mul (cuspDirection_prod_top i))
    have h := mC.smul (r := 2) (ghardy w hw)
    apply h.ae_eq
    filter_upwards with z
    change C z • (g z • ‖z.2‖⁻¹ • U w [] z) = dd j i z • G w [] z
    simp only [C, G, g, dd, cuspDirectionDerivative, cuspGaugeJet_nil, div_eq_mul_inv]
    module
  have h1 (w : List (Fin n)) (j : Fin 3) (hw : w.length ≤ a) := cuspGauge_mixedWeakY ζ
    (hU.memLp w [j] hw (by simp)) (fun i => hU.memLp w [i, j] hw (by simp))
    (hU.weakY w [j] hw (by simp)) (gm w [j] hw (by simp)) (fun i => gm w [i, j] hw (by simp))
  have h2base (w : List (Fin n)) (j : Fin 3) (hw : w.length ≤ a) :
      MemLp (fun z => ζ • (d j z • G w [] z)) 2 volume := by
    have h := ((cuspDirection_prod_top j).const_mul ζ).smul (r := 2) (gm w [] hw (by simp))
    apply h.ae_eq
    filter_upwards with z
    change (ζ * cuspDirection j z.2) • (g z • U w [] z) = ζ • (d j z • G w [] z)
    simp only [G, g, d, cuspGaugeJet_nil]
    module
  have dirGaugeMem (w : List (Fin n)) (i : Fin 3) (v : List (Fin 3))
      (hw : w.length ≤ a) (hv : v.length ≤ 2) :
      MemLp (fun z => (ζ * d i z * g z) • U w v z) 2 volume := by
    have h := ((cuspDirection_prod_top i).const_mul ζ).smul (r := 2) (gm w v hw hv)
    apply h.ae_eq
    filter_upwards with z
    change (ζ * cuspDirection i z.2) • (g z • U w v z) = (ζ * d i z * g z) • U w v z
    simp only [g, d]
    module
  have hstepY (w : List (Fin n)) (j : Fin 3) (hw : w.length ≤ a) :
      HasMixedWeakGradientY (G w [j]) (fun i => G w [i, j]) := by
    have h := (h1 w j hw).2.add ((hdir w j hw).2.smul ζ)
      (by simpa only [g] using (gm w [j] hw (by simp)).locallyIntegrable (by norm_num))
      (by simpa only [G, g, d, cuspGaugeJet_nil] using
        (h2base w j hw).locallyIntegrable (by norm_num))
      (fun i => by simpa only [g, d] using ((h1 w j hw).1 i).locallyIntegrable (by norm_num))
      (fun i => by
        change LocallyIntegrable (fun z => ζ • (dd j i z • G w [] z + d j z • G w [i] z)) volume
        exact (((hdir w j hw).1 i).const_smul ζ).locallyIntegrable (by norm_num))
    have eb : (fun z => g z • U w [j] z + ζ • (d j z • G w [] z)) = G w [j] := by
      funext z
      simp only [G, cuspGaugeJet_nil, cuspGaugeJet_one]
      module
    have ed : (fun i z => ((ζ * d i z) • (g z • U w [j] z) + g z • U w [i, j] z) +
        ζ • (dd j i z • G w [] z + d j z • G w [i] z)) = (fun i => G w [i, j]) := by
      funext i z
      simp only [G, cuspGaugeJet_nil, cuspGaugeJet_one, cuspGaugeJet_two]
      module
    rw [← eb, ← ed]
    exact h
  have hmem : ∀ w v, w.length ≤ a → v.length ≤ 2 → MemLp (G w v) 2 volume := by
    intro w v hw hv
    cases v with
    | nil => exact gm w [] hw (by simp)
    | cons j v =>
        cases v with
        | nil => exact (h0 w hw).1 j
        | cons k v =>
            have hv0 : v = [] := by
              cases v with
              | nil => rfl
              | cons l v => simp at hv
            subst v
            have hm := ((h1 w k hw).1 j).add (((hdir w k hw).1 j).const_smul ζ)
            have ed : (fun z => ((ζ * d j z) • (g z • U w [k] z) + g z • U w [j, k] z) +
                ζ • (dd k j z • G w [] z + d k z • G w [j] z)) = G w [j, k] := by
              funext z
              simp only [G, cuspGaugeJet_nil, cuspGaugeJet_one, cuspGaugeJet_two]
              module
            rw [← ed]
            exact hm
  have hX0 (w : List (Fin n)) (hw : w.length < a) :
      HasMixedWeakGradientX (G w []) (fun k => G (k :: w) []) := by
    exact mixedWeakX_smulY (cuspGauge ζ) (fun x hx => cuspGauge_contDiffAt ζ hx)
      (gm w [] hw.le (by simp))
      (fun k => gm (k :: w) [] (by simp only [List.length_cons]; omega) (by simp))
      (hU.weakX w [] hw (by simp))
  have hX1 (w : List (Fin n)) (j : Fin 3) (hw : w.length < a) :
      HasMixedWeakGradientX (G w [j]) (fun k => G (k :: w) [j]) := by
    have h₁ := mixedWeakX_smulY (cuspGauge ζ) (fun x hx => cuspGauge_contDiffAt ζ hx)
      (gm w [j] hw.le (by simp))
      (fun k => gm (k :: w) [j] (by simp only [List.length_cons]; omega) (by simp))
      (hU.weakX w [j] hw (by simp))
    have h₂ := (mixedWeakX_smulY (cuspDirection j) (fun x hx => cuspDirection_contDiffAt j hx)
      ((cuspDirection_prod_top j).smul (r := 2) (gm w [] hw.le (by simp)))
      (fun (k : Fin n) => (cuspDirection_prod_top j).smul (r := 2)
        (gm (k :: w) [] (by simp only [List.length_cons]; omega) (by simp))) (hX0 w hw)).smul ζ
    have h := h₁.add h₂
      (by simpa only [g] using (gm w [j] hw.le (by simp)).locallyIntegrable (by norm_num))
      (by simpa only [G, g, d, cuspGaugeJet_nil, Pi.smul_apply] using
        (h2base w j hw.le).locallyIntegrable (by norm_num))
      (fun (k : Fin n) => by simpa only [g] using
        (gm (k :: w) [j] (by simp only [List.length_cons]; omega) (by simp)).locallyIntegrable (by norm_num))
      (fun (k : Fin n) => by simpa only [G, g, d, cuspGaugeJet_nil, Pi.smul_apply] using
        (h2base (k :: w) j (by simp only [List.length_cons]; omega)).locallyIntegrable (by norm_num))
    have eb : (fun z => g z • U w [j] z + ζ • (d j z • G w [] z)) = G w [j] := by
      funext z
      simp only [G, cuspGaugeJet_nil, cuspGaugeJet_one]
      module
    have ed : (fun k z => g z • U (k :: w) [j] z +
        ζ • (d j z • G (k :: w) [] z)) = (fun k => G (k :: w) [j]) := by
      funext k z
      simp only [G, cuspGaugeJet_nil, cuspGaugeJet_one]
      module
    rw [← eb, ← ed]
    exact h
  have hX2 (w : List (Fin n)) (i j : Fin 3) (hw : w.length < a) :
      HasMixedWeakGradientX (G w [i, j]) (fun k => G (k :: w) [i, j]) := by
    have hA₁ := mixedWeakX_smulY (fun y => ζ * cuspDirection i y * cuspGauge ζ y)
      (fun x hx => (contDiffAt_const.mul (cuspDirection_contDiffAt i hx)).mul
        (cuspGauge_contDiffAt ζ hx))
      (dirGaugeMem w i [j] hw.le (by simp))
      (fun (k : Fin n) => dirGaugeMem (k :: w) i [j] (by simp only [List.length_cons]; omega) (by simp))
      (hU.weakX w [j] hw (by simp))
    have hA₂ := mixedWeakX_smulY (cuspGauge ζ) (fun x hx => cuspGauge_contDiffAt ζ hx)
      (gm w [i, j] hw.le (by simp))
      (fun (k : Fin n) => gm (k :: w) [i, j] (by simp only [List.length_cons]; omega) (by simp))
      (hU.weakX w [i, j] hw (by simp))
    have hA := hA₁.add hA₂
      (by simpa only [g, d] using (dirGaugeMem w i [j] hw.le (by simp)).locallyIntegrable (by norm_num))
      (by simpa only [g] using (gm w [i, j] hw.le (by simp)).locallyIntegrable (by norm_num))
      (fun (k : Fin n) => (dirGaugeMem (k :: w) i [j]
        (by simp only [List.length_cons]; omega) (by simp)).locallyIntegrable (by norm_num))
      (fun (k : Fin n) => by simpa only [g] using
        (gm (k :: w) [i, j] (by simp only [List.length_cons]; omega) (by simp)).locallyIntegrable (by norm_num))
    have hD₁ := mixedWeakX_smulY (cuspDirectionDerivative j i)
      (fun x hx => cuspDirectionDerivative_contDiffAt j i hx)
      (by simpa only [dd, g] using ddMem w i j hw.le)
      (by
        intro k
        simpa only [dd, g] using ddMem (k :: w) i j (by simp only [List.length_cons]; omega))
      (hX0 w hw)
    have hD₂ := mixedWeakX_smulY (cuspDirection j) (fun x hx => cuspDirection_contDiffAt j hx)
      ((cuspDirection_prod_top j).smul (r := 2) ((h0 w hw.le).1 i))
      (by
        intro k
        exact (cuspDirection_prod_top j).smul (r := 2)
          ((h0 (k :: w) (by simp only [List.length_cons]; omega)).1 i))
      (hX1 w i hw)
    have hD := hD₁.add hD₂
      (by simpa only [dd] using (ddMem w i j hw.le).locallyIntegrable (by norm_num))
      (by
        have hli := ((cuspDirection_prod_top j).smul (r := 2)
          ((h0 w hw.le).1 i)).locallyIntegrable (by norm_num)
        change LocallyIntegrable (fun z => cuspDirection j z.2 • G w [i] z) volume at hli
        exact hli)
      (fun (k : Fin n) => by simpa only [dd] using
        (ddMem (k :: w) i j (by simp only [List.length_cons]; omega)).locallyIntegrable (by norm_num))
      (fun (k : Fin n) => by
        have hli := ((cuspDirection_prod_top j).smul (r := 2)
          ((h0 (k :: w) (by simp only [List.length_cons]; omega)).1 i)).locallyIntegrable (by norm_num)
        change LocallyIntegrable (fun z => cuspDirection j z.2 • G (k :: w) [i] z) volume at hli
        exact hli)
    have h := hA.add (hD.smul ζ)
      (by simpa only [g, d, smul_smul] using ((h1 w j hw.le).1 i).locallyIntegrable (by norm_num))
      (by
        change LocallyIntegrable (fun z => ζ • (dd j i z • G w [] z + d j z • G w [i] z)) volume
        exact (((hdir w j hw.le).1 i).const_smul ζ).locallyIntegrable (by norm_num))
      (fun (k : Fin n) => by simpa only [g, d, smul_smul] using
        ((h1 (k :: w) j (by simp only [List.length_cons]; omega)).1 i).locallyIntegrable (by norm_num))
      (fun (k : Fin n) => by
        change LocallyIntegrable (fun z => ζ •
          (dd j i z • G (k :: w) [] z + d j z • G (k :: w) [i] z)) volume
        exact (((hdir (k :: w) j (by simp only [List.length_cons]; omega)).1 i).const_smul ζ).locallyIntegrable
          (by norm_num))
    have eb : (fun z => (ζ * cuspDirection i z.2 * cuspGauge ζ z.2) • U w [j] z +
        cuspGauge ζ z.2 • U w [i, j] z +
        ζ • (cuspDirectionDerivative j i z.2 • G w [] z + cuspDirection j z.2 • G w [i] z)) =
        G w [i, j] := by
      funext z
      simp only [G, g, d, dd, cuspGaugeJet_nil, cuspGaugeJet_one, cuspGaugeJet_two]
      module
    have ed : (fun k z =>
        (((ζ * d i z) • (g z • U (k :: w) [j] z) + g z • U (k :: w) [i, j] z) +
          ζ • (dd j i z • G (k :: w) [] z + d j z • G (k :: w) [i] z))) =
        (fun k => G (k :: w) [i, j]) := by
      funext k z
      simp only [G, cuspGaugeJet_nil, cuspGaugeJet_one, cuspGaugeJet_two]
      module
    rw [← eb, ← ed]
    simpa only [g, d, dd, smul_smul] using h
  refine ⟨hmem, ?_, ?_⟩
  · intro w v hw hv
    cases v with
    | nil => exact hX0 w hw
    | cons j v =>
        cases v with
        | nil => exact hX1 w j hw
        | cons i v =>
            have hv0 : v = [] := by
              cases v with
              | nil => rfl
              | cons l v => simp at hv
            subst v
            exact hX2 w j i hw
  · intro w v hw hv
    cases v with
    | nil => exact (h0 w hw).2
    | cons j v =>
        have hv0 : v = [] := by
          cases v with
          | nil => rfl
          | cons k v => simp at hv
        subst v
        exact hstepY w j hw

private def prodSwap (n : ℕ) : (EuclideanSpace ℝ (Fin n) × Phys) ≃ₗᵢ[ℝ]
    (Phys × EuclideanSpace ℝ (Fin n)) where
  toLinearEquiv := LinearEquiv.prodComm ℝ _ _
  norm_map' := by intro z; simp [Prod.norm_def, max_comm]

private theorem mixedWeakY_swap {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × Phys → H}
    {g : Fin 3 → EuclideanSpace ℝ (Fin n) × Phys → H}
    (hw : HasMixedWeakGradientY f g) :
    HasMixedWeakGradientX (fun z : Phys × EuclideanSpace ℝ (Fin n) => f z.swap)
      (fun j (z : Phys × EuclideanSpace ℝ (Fin n)) => g j z.swap) := by
  letI : ContinuousSMul ℝ (EuclideanSpace ℝ (Fin n) × Phys) := Prod.continuousSMul
  let R := prodSwap n
  have hR : MeasurePreserving R volume volume := by
    refine ⟨R.continuous.measurable, ?_⟩
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    change Measure.map Prod.swap _ = _
    exact Measure.prod_swap
  have hRe : MeasurableEmbedding R := R.toHomeomorph.measurableEmbedding
  intro ψ hψ hc v
  have hd (z : EuclideanSpace ℝ (Fin n) × Phys) :
      fderiv ℝ (fun z => ψ (R z)) z (0, v) = fderiv ℝ ψ (R z) (v, 0) := by
    have h := (hψ.differentiable (by simp) (R z)).hasFDerivAt.comp z
      R.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
    rw [show (fun z => ψ (R z)) = ψ ∘ R from rfl, h.fderiv]
    rfl
  have h₁ := hw (fun z => ψ (R z)) (hψ.comp R.toContinuousLinearEquiv.contDiff)
    (hc.comp_homeomorph R.toHomeomorph) v
  have c₁ : (∫ z, fderiv ℝ ψ (R z) (v, 0) • f z) =
      ∫ q : Phys × EuclideanSpace ℝ (Fin n), fderiv ℝ ψ q (v, 0) • f q.swap := by
    rw [← hR.integral_comp hRe (fun q : Phys × EuclideanSpace ℝ (Fin n) =>
      fderiv ℝ ψ q (v, 0) • f q.swap)]
    apply integral_congr_ae
    filter_upwards with z
    change fderiv ℝ ψ (R z) (v, 0) • f z = fderiv ℝ ψ (R z) (v, 0) • f (R z).swap
    rfl
  have c₂ : (∫ z, ψ (R z) • ∑ j, v j • g j z) =
      ∫ q : Phys × EuclideanSpace ℝ (Fin n), ψ q • ∑ j, v j • g j q.swap := by
    rw [← hR.integral_comp hRe (fun q : Phys × EuclideanSpace ℝ (Fin n) =>
      ψ q • ∑ j, v j • g j q.swap)]
    apply integral_congr_ae
    filter_upwards with z
    change ψ (R z) • ∑ j, v j • g j z = ψ (R z) • ∑ j, v j • g j (R z).swap
    rfl
  simp only [hd] at h₁
  rw [c₁, c₂] at h₁
  exact h₁

private theorem mixed_invNorm_memLp_and_integral [CompleteSpace H] {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) × Phys → H}
    {g : Fin 3 → EuclideanSpace ℝ (Fin n) × Phys → H}
    (hf : MemLp f 2 volume) (hg : ∀ j, MemLp (g j) 2 volume)
    (hw : HasMixedWeakGradientY f g) :
    MemLp (fun z => ‖z.2‖⁻¹ • f z) 2 volume ∧
      (∫ z, ‖‖z.2‖⁻¹ • f z‖ ^ 2) ≤ 4 * ∑ j, ∫ z, ‖g j z‖ ^ 2 := by
  let R := prodSwap n
  have hRs : MeasurePreserving R.symm volume volume := by
    refine ⟨R.symm.continuous.measurable, ?_⟩
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    change Measure.map Prod.swap _ = _
    exact Measure.prod_swap
  let fs : Phys × EuclideanSpace ℝ (Fin n) → H := fun q => f q.swap
  let gs : Fin 3 → Phys × EuclideanSpace ℝ (Fin n) → H := fun j q => g j q.swap
  have mfs : MemLp fs 2 volume := hf.comp_measurePreserving hRs
  have mgs (j : Fin 3) : MemLp (gs j) 2 volume :=
    (hg j).comp_measurePreserving hRs
  have wfs : HasHilbertWeakGradientN (mixedSlice fs) (fun j => mixedSlice (gs j)) :=
    (mixedWeakY_swap hw).hasHilbertWeakGradientN_mixedSlice mfs mgs
  have hLp := invNorm_memLp_and_integral (memLp_mixedSlice mfs)
    (fun j => memLp_mixedSlice (mgs j)) wfs
  let Hf : Phys × EuclideanSpace ℝ (Fin n) → H := fun q => ‖q.1‖⁻¹ • f q.swap
  have smH : AEStronglyMeasurable Hf volume :=
    (continuous_norm.measurable.comp measurable_fst).inv.aestronglyMeasurable.smul mfs.aestronglyMeasurable
  have hslice (y : Phys) (hy : MemLp (fun X => fs (y, X)) 2 volume) :
      mixedSlice Hf y = ‖y‖⁻¹ • mixedSlice fs y := by
    have hH : MemLp (fun X => Hf (y, X)) 2 volume := hy.const_smul ‖y‖⁻¹
    rw [mixedSlice_of_memLp hH, mixedSlice_of_memLp hy]
    apply Lp.ext
    filter_upwards [hH.coeFn_toLp, hy.coeFn_toLp, Lp.coeFn_smul ‖y‖⁻¹ (hy.toLp _)] with X h1 h2 h3
    rw [h1, h3, Pi.smul_apply, h2]
  have hiter : ∀ᵐ y ∂volume, (∫ X, ‖Hf (y, X)‖ ^ 2) =
      ‖‖y‖⁻¹ • mixedSlice fs y‖ ^ 2 := by
    filter_upwards [ae_memLp_mixedSlice mfs] with y hy
    have hH : MemLp (fun X => Hf (y, X)) 2 volume := hy.const_smul ‖y‖⁻¹
    rw [← norm_sq_mixedSlice hH, hslice y hy]
  have hout : Integrable (fun y => ‖‖y‖⁻¹ • mixedSlice fs y‖ ^ 2) :=
    hLp.1.integrable_norm_pow (by norm_num)
  have hout' : Integrable (fun y => ∫ X, ‖Hf (y, X)‖ ^ 2) := hout.congr (by
    filter_upwards [hiter] with y hy
    exact hy.symm)
  have mH : MemLp Hf 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm smH).mpr
    rw [Measure.volume_eq_prod]
    apply (integrable_prod_iff (smH.norm.pow 2)).mpr
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_memLp_mixedSlice mfs] with y hy
      exact (hy.const_smul ‖y‖⁻¹).integrable_norm_pow (by norm_num)
    · simpa only [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)] using hout'
  have hleft : (∫ q, ‖Hf q‖ ^ 2) = ∫ y, ‖‖y‖⁻¹ • mixedSlice fs y‖ ^ 2 := by
    rw [Measure.volume_eq_prod, integral_prod _ (mH.integrable_norm_pow (by norm_num))]
    exact integral_congr_ae hiter
  have hswap : (∫ q, ‖Hf q‖ ^ 2) ≤
      4 * ∑ j, ∫ q : Phys × EuclideanSpace ℝ (Fin n), ‖g j q.swap‖ ^ 2 := by
    rw [hleft]
    simpa only [gs, integral_norm_sq_mixedSlice (mgs _)] using hLp.2
  have hR : MeasurePreserving R volume volume := by
    refine ⟨R.continuous.measurable, ?_⟩
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    change Measure.map Prod.swap _ = _
    exact Measure.prod_swap
  have hRe : MeasurableEmbedding R := R.toHomeomorph.measurableEmbedding
  constructor
  · have h := mH.comp_measurePreserving hR
    apply h.ae_eq
    filter_upwards with z
    rcases z with ⟨X, y⟩
    rfl
  · have hHf : (∫ z, ‖‖z.2‖⁻¹ • f z‖ ^ 2) = ∫ q, ‖Hf q‖ ^ 2 := by
      rw [← hR.integral_comp hRe (fun q => ‖Hf q‖ ^ 2)]
      apply integral_congr_ae
      filter_upwards with z
      rcases z with ⟨X, y⟩
      rfl
    calc (∫ z, ‖‖z.2‖⁻¹ • f z‖ ^ 2) = ∫ q, ‖Hf q‖ ^ 2 := hHf
      _ ≤ 4 * ∑ j, ∫ q : Phys × EuclideanSpace ℝ (Fin n), ‖g j q.swap‖ ^ 2 := hswap
      _ = 4 * ∑ j, ∫ z, ‖g j z‖ ^ 2 := by
        have hgint : ∀ j : Fin 3, (∫ q : Phys × EuclideanSpace ℝ (Fin n), ‖g j q.swap‖ ^ 2) =
            ∫ z, ‖g j z‖ ^ 2 := by
          intro j
          rw [← hR.integral_comp hRe (fun q : Phys × EuclideanSpace ℝ (Fin n) => ‖g j q.swap‖ ^ 2)]
          apply integral_congr_ae
          filter_upwards with z
          rcases z with ⟨X, y⟩
          rfl
        exact congrArg (fun x : ℝ => 4 * x) (Finset.sum_congr rfl (fun j _ => hgint j))

private theorem cusp_norm_arithmetic {F₀ F₁ F₂ E₀ E₁ E₂ H M ζ C_H : ℝ}
    (hC : 0 ≤ C_H)
    (hE₀ : 0 ≤ E₀) (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂)
    (h0 : F₀ ≤ M ^ 2 * E₀)
    (h1 : F₁ ≤ 2 * M ^ 2 * E₁ + 6 * M ^ 2 * ζ ^ 2 * E₀)
    (h2 : F₂ ≤ 4 * M ^ 2 * E₂ + 24 * M ^ 2 * ζ ^ 2 * E₁ +
      288 * M ^ 2 * ζ ^ 2 * H + 72 * M ^ 2 * ζ ^ 4 * E₀)
    (hH : H ≤ C_H * (E₀ + E₁)) :
    F₀ + F₁ + F₂ ≤ 1000 * (1 + M ^ 2) * (1 + ζ ^ 4) * (1 + C_H) * (E₀ + E₁ + E₂) := by
  have hA : 0 ≤ M ^ 2 := sq_nonneg M
  have hB : 0 ≤ ζ ^ 2 := sq_nonneg ζ
  have hB4 : 0 ≤ ζ ^ 4 := by positivity
  have hBpow : ζ ^ 2 ≤ 1 + ζ ^ 4 := by nlinarith [sq_nonneg (ζ ^ 2 - 1)]
  have hHH := mul_le_mul_of_nonneg_left hH (by positivity : 0 ≤ 288 * M ^ 2 * ζ ^ 2)
  have hAB : 0 ≤ M ^ 2 * ζ ^ 2 := mul_nonneg hA hB
  have hAC : 0 ≤ M ^ 2 * C_H := mul_nonneg hA hC
  have hBC : 0 ≤ ζ ^ 2 * C_H := mul_nonneg hB hC
  have hABC : 0 ≤ M ^ 2 * ζ ^ 2 * C_H := mul_nonneg hAB hC
  have hAB4 : 0 ≤ M ^ 2 * ζ ^ 4 := mul_nonneg hA hB4
  have hmulB : M ^ 2 * ζ ^ 2 * C_H ≤ M ^ 2 * (1 + ζ ^ 4) * C_H := by
    have h := mul_le_mul_of_nonneg_left hBpow hAC
    nlinarith
  have hmul : M ^ 2 * ζ ^ 2 ≤ M ^ 2 * (1 + ζ ^ 4) :=
    mul_le_mul_of_nonneg_left hBpow hA
  have hmulE0 := mul_le_mul_of_nonneg_right hmul hE₀
  have hmulE1 := mul_le_mul_of_nonneg_right hmul hE₁
  have hmulBE0 := mul_le_mul_of_nonneg_right hmulB hE₀
  have hmulBE1 := mul_le_mul_of_nonneg_right hmulB hE₁
  have hZ : 0 ≤ ζ ^ 4 * C_H := mul_nonneg hB4 hC
  have hMZC : 0 ≤ M ^ 2 * ζ ^ 4 * C_H := mul_nonneg hAB4 hC
  nlinarith only [h0, h1, h2, hHH, hmulE0, hmulE1, hmulBE0, hmulBE1,
    hE₀, hE₁, hE₂,
    mul_nonneg hA hE₀, mul_nonneg hA hE₁, mul_nonneg hA hE₂,
    mul_nonneg hB4 hE₀, mul_nonneg hB4 hE₁, mul_nonneg hB4 hE₂,
    mul_nonneg hAB4 hE₀, mul_nonneg hAB4 hE₁, mul_nonneg hAB4 hE₂,
    mul_nonneg hC hE₀, mul_nonneg hC hE₁, mul_nonneg hC hE₂,
    mul_nonneg hAC hE₀, mul_nonneg hAC hE₁, mul_nonneg hAC hE₂,
    mul_nonneg hZ hE₀, mul_nonneg hZ hE₁, mul_nonneg hZ hE₂,
    mul_nonneg hMZC hE₀, mul_nonneg hMZC hE₁, mul_nonneg hMZC hE₂]

private theorem cuspDirection_abs_le {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    |cuspDirection i x| ≤ 1 := by
  change |x i / ‖x‖| ≤ 1
  rw [abs_div, abs_norm]
  by_cases h : x = 0
  · simp [h]
  exact (div_le_one (norm_pos_iff.mpr h)).mpr (PiLp.norm_apply_le x i)

private theorem cuspDirectionDerivative_abs_le {n : ℕ} (i j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) : |cuspDirectionDerivative i j x| ≤ 2 * ‖x‖⁻¹ := by
  have hnum : |(if i = j then (1 : ℝ) else 0) - cuspDirection i x * cuspDirection j x| ≤ 2 := by
    calc |(if i = j then (1 : ℝ) else 0) - cuspDirection i x * cuspDirection j x| ≤
        |(if i = j then (1 : ℝ) else 0)| + |cuspDirection i x * cuspDirection j x| := abs_sub _ _
      _ ≤ 1 + 1 := by
        have hi := cuspDirection_abs_le i x
        have hj := cuspDirection_abs_le j x
        have hp : |cuspDirection i x * cuspDirection j x| ≤ 1 := by
          rw [abs_mul]
          nlinarith [abs_nonneg (cuspDirection i x), abs_nonneg (cuspDirection j x)]
        have hif : |(if i = j then (1 : ℝ) else 0)| ≤ 1 := by split <;> simp
        exact add_le_add hif hp
      _ = 2 := by norm_num
  change |((if i = j then (1 : ℝ) else 0) - cuspDirection i x * cuspDirection j x) / ‖x‖| ≤ _
  rw [abs_div, abs_norm, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr (norm_nonneg _))

private theorem local_cusp_norm [CompleteSpace H] {s : ℝ} (hs : 0 < s)
    (ζ C_H : ℝ) (hC : 0 ≤ C_H) (J : List (Fin 3) → Phys → H)
    (hJ : IsHilbertSobolevJetOn (ball 0 s) 2 J)
    (hardy : MemLp (fun x => ‖x‖⁻¹ • J [] x) 2 (volume.restrict (ball 0 s)))
    (hHardy : (∫ x in ball 0 s, ‖‖x‖⁻¹ • J [] x‖ ^ 2) ≤
      C_H * (localJetIntegral (ball 0 s) J 0 [] + localJetIntegral (ball 0 s) J 1 [])) :
    localJetNormSq (ball 0 s)
      (cuspGaugeJet (cuspGauge ζ) cuspDirection cuspDirectionDerivative ζ J) 2 ≤
    1000 * (1 + Real.exp (|ζ| * s) ^ 2) * (1 + ζ ^ 4) * (1 + C_H) *
      localJetNormSq (ball 0 s) J 2 := by
  let M := Real.exp (|ζ| * s)
  let U := ball (0 : Phys) s
  let G := cuspGaugeJet (cuspGauge ζ) cuspDirection cuspDirectionDerivative ζ J
  have hM : 0 ≤ M := Real.exp_nonneg _
  have hG : IsHilbertSobolevJetOn U 2 G := cuspGaugeJet_on_ball hs ζ J hJ hardy
  have gm (w : List (Fin 3)) (hw : w.length ≤ 2) :
      MemLp (fun x => cuspGauge ζ x • J w x) 2 (volume.restrict U) :=
    cuspGauge_memLp_ball ζ (hJ.memLp w hw)
  have hgBound (w : List (Fin 3)) (hw : w.length ≤ 2) :
      ∀ᵐ x ∂volume.restrict U, ‖cuspGauge ζ x • J w x‖ ≤ M * ‖J w x‖ := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [norm_smul, Real.norm_eq_abs]
    change |Real.exp (ζ * ‖x‖)| * ‖J w x‖ ≤ M * ‖J w x‖
    rw [abs_of_pos (Real.exp_pos _)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    have hxs : ‖x‖ < s := by simpa only [U, mem_ball_zero_iff] using hx
    exact (mul_le_mul_of_nonneg_right (le_abs_self ζ) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hxs.le (abs_nonneg ζ))
  have hE := cuspGaugeJet_energy_bounds (μ := volume.restrict U)
    (cuspGauge ζ) cuspDirection cuspDirectionDerivative (fun x => ‖x‖⁻¹) ζ M J hM
    (hJ.memLp) (hG.memLp) gm
    (fun i => (cuspDirection_memLp_top i).mono_measure Measure.restrict_le_self)
    hgBound (fun i x => cuspDirection_abs_le i x)
    (fun i j x => cuspDirectionDerivative_abs_le i j x)
    (fun x => inv_nonneg.mpr (norm_nonneg _)) hardy
  let E₀ := localJetIntegral U J 0 []
  let E₁ := localJetIntegral U J 1 []
  let E₂ := localJetIntegral U J 2 []
  let F₀ := localJetIntegral U G 0 []
  let F₁ := localJetIntegral U G 1 []
  let F₂ := localJetIntegral U G 2 []
  let H := ∫ x in U, ‖‖x‖⁻¹ • J [] x‖ ^ 2
  have h0 : F₀ ≤ M ^ 2 * E₀ := hE.1
  have h1 : F₁ ≤ 2 * M ^ 2 * E₁ + 6 * M ^ 2 * ζ ^ 2 * E₀ := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hE.2.1 i)
    change (∑ i, ∫ x in U, ‖G [i] x‖ ^ 2) ≤ _
    calc (∑ i, ∫ x in U, ‖G [i] x‖ ^ 2) ≤
        ∑ i, (2 * M ^ 2 * (∫ x in U, ‖J [i] x‖ ^ 2) +
          2 * M ^ 2 * ζ ^ 2 * (∫ x in U, ‖J [] x‖ ^ 2)) := h
      _ = 2 * M ^ 2 * E₁ + 6 * M ^ 2 * ζ ^ 2 * E₀ := by
        simp only [E₀, E₁, localJetIntegral, Finset.sum_add_distrib, ← Finset.mul_sum]
        simp [Finset.mul_sum]
        ring
  have h2 : F₂ ≤ 4 * M ^ 2 * E₂ + 24 * M ^ 2 * ζ ^ 2 * E₁ +
      288 * M ^ 2 * ζ ^ 2 * H + 72 * M ^ 2 * ζ ^ 4 * E₀ := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      Finset.sum_le_sum (s := Finset.univ) (fun j _ => hE.2.2 j i))
    change (∑ i, ∑ j, ∫ x in U, ‖G [j, i] x‖ ^ 2) ≤ _
    calc (∑ i, ∑ j, ∫ x in U, ‖G [j, i] x‖ ^ 2) ≤
        ∑ i, ∑ j, (4 * M ^ 2 * (∫ x in U, ‖J [j, i] x‖ ^ 2) +
          4 * M ^ 2 * ζ ^ 2 * (∫ x in U, ‖J [i] x‖ ^ 2) +
          4 * M ^ 2 * ζ ^ 2 * (∫ x in U, ‖J [j] x‖ ^ 2) +
          32 * M ^ 2 * ζ ^ 2 * H + 8 * M ^ 2 * ζ ^ 4 * (∫ x in U, ‖J [] x‖ ^ 2)) := h
      _ = 4 * M ^ 2 * E₂ + 24 * M ^ 2 * ζ ^ 2 * E₁ +
          288 * M ^ 2 * ζ ^ 2 * H + 72 * M ^ 2 * ζ ^ 4 * E₀ := by
        simp only [E₀, E₁, E₂, localJetIntegral, Finset.sum_add_distrib, ← Finset.mul_sum]
        simp [Finset.mul_sum]
        ring_nf
        simp only [show (24 : ℝ) = 12 * 2 by norm_num, ← mul_assoc, ← Finset.sum_mul]
  have hH0 : 0 ≤ H := integral_nonneg fun _ => sq_nonneg _
  have hE0 : 0 ≤ E₀ := integral_nonneg fun _ => sq_nonneg _
  have hE1 : 0 ≤ E₁ := by
    dsimp [E₁, localJetIntegral]
    positivity
  have hE2 : 0 ≤ E₂ := by
    dsimp [E₂, localJetIntegral]
    positivity
  have hA := cusp_norm_arithmetic hC hE0 hE1 hE2 h0 h1 h2 hHardy
  simpa only [localJetNormSq, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    F₀, F₁, F₂, E₀, E₁, E₂, U, G, M] using hA

private theorem mixed_cusp_norm [CompleteSpace H] {n a : ℕ} (ζ s : ℝ) (hs : 0 < s)
    (U : List (Fin n) → List (Fin 3) → EuclideanSpace ℝ (Fin n) × Phys → H)
    (hU : IsMixedSobolevJet a 2 U)
    (support : ∀ w v, w.length ≤ a → v.length ≤ 2 →
      ∀ᵐ z ∂volume, s < ‖z.2‖ → U w v z = 0) :
    let G := fun w v z => cuspGaugeJet
      (fun z : EuclideanSpace ℝ (Fin n) × Phys => cuspGauge ζ z.2)
      (fun (i : Fin 3) (z : EuclideanSpace ℝ (Fin n) × Phys) => cuspDirection i z.2)
      (fun (i j : Fin 3) (z : EuclideanSpace ℝ (Fin n) × Phys) => cuspDirectionDerivative i j z.2)
      ζ (fun v z => U w v z) v z
    mixedJetNormSq G a 2 ≤ 1000 * (1 + Real.exp (|ζ| * s) ^ 2) * (1 + ζ ^ 4) * (1 + 4) *
      mixedJetNormSq U a 2 := by
  dsimp only
  let g : EuclideanSpace ℝ (Fin n) × Phys → ℝ := fun z => cuspGauge ζ z.2
  let d : Fin 3 → EuclideanSpace ℝ (Fin n) × Phys → ℝ := fun i z => cuspDirection i z.2
  let dd : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin n) × Phys → ℝ :=
    fun i j z => cuspDirectionDerivative i j z.2
  let G := fun w v z => cuspGaugeJet g d dd ζ (fun v z => U w v z) v z
  let Hf := fun w v z => ‖z.2‖⁻¹ • U w v z
  let M := Real.exp (|ζ| * s)
  have hM : 0 ≤ M := Real.exp_nonneg _
  have hardy (w : List (Fin n)) (hw : w.length ≤ a) : MemLp (Hf w []) 2 volume :=
    (mixed_invNorm_memLp_and_integral (hU.memLp w [] hw (by simp))
      (fun j => hU.memLp w [j] hw (by simp)) (hU.weakY w [] hw (by simp))).1
  have hG : IsMixedSobolevJet a 2 G := mixed_cuspGaugeJet ζ s hs U hU support hardy
  have gm (w : List (Fin n)) (v : List (Fin 3)) (hw : w.length ≤ a) (hv : v.length ≤ 2) :
      MemLp (fun z => g z • U w v z) 2 volume :=
    cuspGauge_memLp_mixed ζ s (hU.memLp w v hw hv) (support w v hw hv)
  have hgBound (w : List (Fin n)) (v : List (Fin 3)) (hw : w.length ≤ a) (hv : v.length ≤ 2) :
      ∀ᵐ z ∂volume, ‖g z • U w v z‖ ≤ M * ‖U w v z‖ := by
    filter_upwards [support w v hw hv] with z hz
    by_cases h : s < ‖z.2‖
    · simp [hz h]
    rw [norm_smul, Real.norm_eq_abs]
    change |Real.exp (ζ * ‖z.2‖)| * ‖U w v z‖ ≤ M * ‖U w v z‖
    rw [abs_of_pos (Real.exp_pos _)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    have hle : ‖z.2‖ ≤ s := le_of_not_gt h
    exact (mul_le_mul_of_nonneg_right (le_abs_self ζ) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hle (abs_nonneg ζ))
  have hE (w : List (Fin n)) (hw : w.length ≤ a) :=
    cuspGaugeJet_energy_bounds (μ := volume) g d dd (fun z => ‖z.2‖⁻¹) ζ M
      (fun v z => U w v z) hM (fun v hv => hU.memLp w v hw hv)
      (fun v hv => hG.memLp w v hw hv) (fun v hv => gm w v hw hv)
      (fun i => cuspDirection_prod_top i) (fun v hv => hgBound w v hw hv)
      (fun i z => cuspDirection_abs_le i z.2) (fun i j z => cuspDirectionDerivative_abs_le i j z.2)
      (fun z => inv_nonneg.mpr (norm_nonneg _)) (hardy w hw)
  have h0lift : ∀ (i : ℕ) (w : List (Fin n)), i + w.length ≤ a →
      mixedJetIntegral G i 0 w [] ≤ M ^ 2 * mixedJetIntegral U i 0 w [] := by
    intro i
    induction i with
    | zero => intro w hw; simpa only [mixedJetIntegral, G] using (hE w (by simpa using hw)).1
    | succ i ih =>
        intro w hw
        simp only [mixedJetIntegral, Finset.mul_sum]
        exact Finset.sum_le_sum (s := Finset.univ)
          (fun j _ => ih (j :: w) (by simp only [List.length_cons]; omega))
  have h1lift : ∀ (i : ℕ) (w : List (Fin n)) (k : Fin 3), i + w.length ≤ a →
      mixedJetIntegral G i 0 w [k] ≤ 2 * M ^ 2 * mixedJetIntegral U i 0 w [k] +
        2 * M ^ 2 * ζ ^ 2 * mixedJetIntegral U i 0 w [] := by
    intro i
    induction i with
    | zero => intro w k hw; simpa only [mixedJetIntegral, G] using (hE w (by simpa using hw)).2.1 k
    | succ i ih =>
        intro w k hw
        simp only [mixedJetIntegral, Finset.mul_sum]
        exact (Finset.sum_le_sum (s := Finset.univ)
          (fun j _ => ih (j :: w) k (by simp only [List.length_cons]; omega))).trans_eq
            Finset.sum_add_distrib
  have h2lift : ∀ (i : ℕ) (w : List (Fin n)) (j k : Fin 3), i + w.length ≤ a →
      mixedJetIntegral G i 0 w [j, k] ≤ 4 * M ^ 2 * mixedJetIntegral U i 0 w [j, k] +
        4 * M ^ 2 * ζ ^ 2 * mixedJetIntegral U i 0 w [k] +
        4 * M ^ 2 * ζ ^ 2 * mixedJetIntegral U i 0 w [j] +
        32 * M ^ 2 * ζ ^ 2 * mixedJetIntegral Hf i 0 w [] +
        8 * M ^ 2 * ζ ^ 4 * mixedJetIntegral U i 0 w [] := by
    intro i
    induction i with
    | zero => intro w j k hw; simpa only [mixedJetIntegral, G, Hf] using
      (hE w (by simpa using hw)).2.2 j k
    | succ i ih =>
        intro w j k hw
        simp only [mixedJetIntegral, Finset.mul_sum]
        exact (Finset.sum_le_sum (s := Finset.univ)
          (fun l _ => ih (l :: w) j k (by simp only [List.length_cons]; omega))).trans_eq (by
            simp only [Finset.sum_add_distrib])
  have hHardyLift : ∀ (i : ℕ) (w : List (Fin n)), i + w.length ≤ a →
      mixedJetIntegral Hf i 0 w [] ≤
        4 * (mixedJetIntegral U i 0 w [] + mixedJetIntegral U i 1 w []) := by
    intro i
    induction i with
    | zero =>
        intro w hw
        have h := (mixed_invNorm_memLp_and_integral (hU.memLp w [] (by simpa using hw) (by simp))
          (fun j => hU.memLp w [j] (by simpa using hw) (by simp))
          (hU.weakY w [] (by simpa using hw) (by simp))).2
        have h0 : 0 ≤ ∫ z, ‖U w [] z‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
        simp only [mixedJetIntegral]
        nlinarith
    | succ i ih =>
        intro w hw
        simp only [mixedJetIntegral, Finset.mul_sum]
        calc
          (∑ j, mixedJetIntegral Hf i 0 (j :: w) []) ≤
              ∑ j, 4 * (mixedJetIntegral U i 0 (j :: w) [] +
                mixedJetIntegral U i 1 (j :: w) []) :=
            Finset.sum_le_sum (s := Finset.univ)
              (fun j _ => ih (j :: w) (by simp only [List.length_cons]; omega))
          _ = 4 * ((∑ j, mixedJetIntegral U i 0 (j :: w) []) +
              ∑ j, mixedJetIntegral U i 1 (j :: w) []) := by
            simp_rw [mul_add]
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  let E₀ := ∑ i ∈ Finset.range (a + 1), mixedJetIntegral U i 0 [] []
  let E₁ := ∑ i ∈ Finset.range (a + 1), mixedJetIntegral U i 1 [] []
  let E₂ := ∑ i ∈ Finset.range (a + 1), mixedJetIntegral U i 2 [] []
  let F₀ := ∑ i ∈ Finset.range (a + 1), mixedJetIntegral G i 0 [] []
  let F₁ := ∑ i ∈ Finset.range (a + 1), mixedJetIntegral G i 1 [] []
  let F₂ := ∑ i ∈ Finset.range (a + 1), mixedJetIntegral G i 2 [] []
  let H := ∑ i ∈ Finset.range (a + 1), mixedJetIntegral Hf i 0 [] []
  have h0 : F₀ ≤ M ^ 2 * E₀ := by
    have h := Finset.sum_le_sum (s := Finset.range (a + 1))
      (fun i hi => h0lift i [] (by have hi' := Finset.mem_range.mp hi; simpa using (Nat.le_of_lt_succ hi')))
    simpa only [F₀, E₀, Finset.mul_sum] using h
  have h1level (i : ℕ) (hi : i ≤ a) : mixedJetIntegral G i 1 [] [] ≤
      2 * M ^ 2 * mixedJetIntegral U i 1 [] [] + 6 * M ^ 2 * ζ ^ 2 * mixedJetIntegral U i 0 [] [] := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun k _ => h1lift i [] k (by simpa using hi))
    calc mixedJetIntegral G i 1 [] [] = ∑ k, mixedJetIntegral G i 0 [] [k] :=
      mixedJetIntegral_succ_right G i 0 [] []
      _ ≤ ∑ k, (2 * M ^ 2 * mixedJetIntegral U i 0 [] [k] +
          2 * M ^ 2 * ζ ^ 2 * mixedJetIntegral U i 0 [] []) := h
      _ = _ := by
        simp only [mixedJetIntegral_succ_right, Finset.sum_add_distrib, Finset.mul_sum]
        simp [Finset.mul_sum]
        ring_nf
  have h2level (i : ℕ) (hi : i ≤ a) : mixedJetIntegral G i 2 [] [] ≤
      4 * M ^ 2 * mixedJetIntegral U i 2 [] [] + 24 * M ^ 2 * ζ ^ 2 * mixedJetIntegral U i 1 [] [] +
      288 * M ^ 2 * ζ ^ 2 * mixedJetIntegral Hf i 0 [] [] +
      72 * M ^ 2 * ζ ^ 4 * mixedJetIntegral U i 0 [] [] := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
      Finset.sum_le_sum (s := Finset.univ) (fun k _ => h2lift i [] k j (by simpa using hi)))
    have htwo : mixedJetIntegral G i 2 [] [] = ∑ j, ∑ k, mixedJetIntegral G i 0 [] [k, j] := by
      rw [mixedJetIntegral_succ_right]
      apply Finset.sum_congr rfl
      intro j hj
      rw [mixedJetIntegral_succ_right]
    calc mixedJetIntegral G i 2 [] [] = ∑ j, ∑ k, mixedJetIntegral G i 0 [] [k, j] := htwo
      _ ≤ ∑ j, ∑ k, (4 * M ^ 2 * mixedJetIntegral U i 0 [] [k, j] +
          4 * M ^ 2 * ζ ^ 2 * mixedJetIntegral U i 0 [] [j] +
          4 * M ^ 2 * ζ ^ 2 * mixedJetIntegral U i 0 [] [k] +
          32 * M ^ 2 * ζ ^ 2 * mixedJetIntegral Hf i 0 [] [] +
          8 * M ^ 2 * ζ ^ 4 * mixedJetIntegral U i 0 [] []) := h
      _ = _ := by
        simp only [mixedJetIntegral_succ_right, Finset.sum_add_distrib, Finset.mul_sum]
        simp [Finset.mul_sum]
        ring_nf
        simp only [show (24 : ℝ) = 12 * 2 by norm_num, ← mul_assoc, ← Finset.sum_mul]
  have h1 : F₁ ≤ 2 * M ^ 2 * E₁ + 6 * M ^ 2 * ζ ^ 2 * E₀ := by
    have h := Finset.sum_le_sum (s := Finset.range (a + 1))
      (fun i hi => h1level i (by have hi' := Finset.mem_range.mp hi; simpa using (Nat.le_of_lt_succ hi')))
    have heq : (∑ i ∈ Finset.range (a + 1),
        (2 * M ^ 2 * mixedJetIntegral U i 1 [] [] + 6 * M ^ 2 * ζ ^ 2 * mixedJetIntegral U i 0 [] [])) =
        2 * M ^ 2 * E₁ + 6 * M ^ 2 * ζ ^ 2 * E₀ := by
      simp only [E₀, E₁, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact h.trans_eq heq
  have h2 : F₂ ≤ 4 * M ^ 2 * E₂ + 24 * M ^ 2 * ζ ^ 2 * E₁ +
      288 * M ^ 2 * ζ ^ 2 * H + 72 * M ^ 2 * ζ ^ 4 * E₀ := by
    have h := Finset.sum_le_sum (s := Finset.range (a + 1))
      (fun i hi => h2level i (by have hi' := Finset.mem_range.mp hi; simpa using (Nat.le_of_lt_succ hi')))
    have heq : (∑ i ∈ Finset.range (a + 1),
        (4 * M ^ 2 * mixedJetIntegral U i 2 [] [] + 24 * M ^ 2 * ζ ^ 2 * mixedJetIntegral U i 1 [] [] +
          288 * M ^ 2 * ζ ^ 2 * mixedJetIntegral Hf i 0 [] [] +
          72 * M ^ 2 * ζ ^ 4 * mixedJetIntegral U i 0 [] [])) =
        4 * M ^ 2 * E₂ + 24 * M ^ 2 * ζ ^ 2 * E₁ + 288 * M ^ 2 * ζ ^ 2 * H +
          72 * M ^ 2 * ζ ^ 4 * E₀ := by
      simp only [E₀, E₁, E₂, H, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact h.trans_eq heq
  have hH : H ≤ 4 * (E₀ + E₁) := by
    have h := Finset.sum_le_sum (s := Finset.range (a + 1))
      (fun i hi => hHardyLift i [] (by have hi' := Finset.mem_range.mp hi; simpa using (Nat.le_of_lt_succ hi')))
    have heq : (∑ i ∈ Finset.range (a + 1),
        4 * (mixedJetIntegral U i 0 [] [] + mixedJetIntegral U i 1 [] [])) = 4 * (E₀ + E₁) := by
      simp only [E₀, E₁, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact h.trans_eq heq
  have hE0 : 0 ≤ E₀ := Finset.sum_nonneg fun _ _ => mixedJetIntegral_nonneg _ _ _ _ _
  have hE1 : 0 ≤ E₁ := Finset.sum_nonneg fun _ _ => mixedJetIntegral_nonneg _ _ _ _ _
  have hE2 : 0 ≤ E₂ := Finset.sum_nonneg fun _ _ => mixedJetIntegral_nonneg _ _ _ _ _
  have hH0 : 0 ≤ H := Finset.sum_nonneg fun _ _ => mixedJetIntegral_nonneg _ _ _ _ _
  have hA := cusp_norm_arithmetic (by norm_num : 0 ≤ (4 : ℝ)) hE0 hE1 hE2 h0 h1 h2 hH
  simpa only [mixedJetNormSq, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    F₀, F₁, F₂, E₀, E₁, E₂, G, g, d, dd, M, Finset.sum_add_distrib] using hA

private theorem localJetIntegral_nonneg {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (J : List (Fin n) → EuclideanSpace ℝ (Fin n) → H) : ∀ k w, 0 ≤ localJetIntegral U J k w
  | 0, w => integral_nonneg fun _ => sq_nonneg _
  | k + 1, w => Finset.sum_nonneg fun j _ => localJetIntegral_nonneg U J k (j :: w)

private theorem localJetNormSq_nonneg {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (J : List (Fin n) → EuclideanSpace ℝ (Fin n) → H) (p : ℕ) : 0 ≤ localJetNormSq U J p :=
  Finset.sum_nonneg fun _ _ => localJetIntegral_nonneg U J _ _

end LogShellTrace

open LogShellTrace

theorem logShellTrace_yCuspGauge_sobolevEquiv_holds : logShellTrace_yCuspGauge_sobolevEquiv_statement := by
  intro ζ s₀ hs
  obtain ⟨C_H, hC_H, hHardy⟩ := invNorm_ball_bound hs
  let D := 1 + C_H + 4
  let C := 1000 * (1 + Real.exp (|ζ| * s₀) ^ 2) * (1 + ζ ^ 4) * D
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_, ?_⟩
  · intro K _ _ _ _ _ J hJ
    let G := cuspGaugeJet (cuspGauge ζ) cuspDirection cuspDirectionDerivative ζ J
    have hb := hHardy (hJ.memLp [] (by simp)) (fun i => hJ.memLp [i] (by simp)) (hJ.weak [] (by simp))
    have hHb : (∫ x in ball 0 s₀, ‖‖x‖⁻¹ • J [] x‖ ^ 2) ≤
        C_H * (localJetIntegral (ball 0 s₀) J 0 [] + localJetIntegral (ball 0 s₀) J 1 []) := by
      convert hb.2 using 1 <;> simp [localJetIntegral]
    have hG : IsHilbertSobolevJetOn (ball 0 s₀) 2 G := cuspGaugeJet_on_ball hs ζ J hJ hb.1
    refine ⟨G, ?_, hG, ?_⟩
    · intro y hy
      rfl
    · have hn := local_cusp_norm hs ζ C_H hC_H J hJ hb.1 hHb
      have hDloc : 1 + C_H ≤ D := by dsimp [D]; linarith
      have hbase : 0 ≤ 1000 * (1 + Real.exp (|ζ| * s₀) ^ 2) * (1 + ζ ^ 4) := by positivity
      exact hn.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hDloc hbase) (localJetNormSq_nonneg _ _ _))
  · intro n a K _ _ _ _ _ U hU support
    let G := fun w v z => cuspGaugeJet
      (fun z : EuclideanSpace ℝ (Fin n) × Phys => cuspGauge ζ z.2)
      (fun (i : Fin 3) (z : EuclideanSpace ℝ (Fin n) × Phys) => cuspDirection i z.2)
      (fun (i j : Fin 3) (z : EuclideanSpace ℝ (Fin n) × Phys) => cuspDirectionDerivative i j z.2)
      ζ (fun v z => U w v z) v z
    have hardy (w : List (Fin n)) (hw : w.length ≤ a) :
        MemLp (fun z => ‖z.2‖⁻¹ • U w [] z) 2 volume :=
      (mixed_invNorm_memLp_and_integral (hU.memLp w [] hw (by simp))
        (fun j => hU.memLp w [j] hw (by simp)) (hU.weakY w [] hw (by simp))).1
    have hG : IsMixedSobolevJet a 2 G := mixed_cuspGaugeJet ζ s₀ hs U hU support hardy
    have hGsupport : ∀ w v, w.length ≤ a → v.length ≤ 2 →
        ∀ᵐ z ∂volume, s₀ < ‖z.2‖ → G w v z = 0 := by
      intro w v hw hv
      cases v with
      | nil =>
          filter_upwards [support w [] hw (by simp)] with z hz hs'
          simp [G, cuspGaugeJet_nil, hz hs']
      | cons j v =>
          cases v with
          | nil =>
              filter_upwards [support w [j] hw (by simp), support w [] hw (by simp)] with z hj h0 hs'
              simp [G, cuspGaugeJet_one, hj hs', h0 hs']
          | cons k v =>
              have hv0 : v = [] := by
                cases v with
                | nil => rfl
                | cons l v => simp at hv
              subst v
              filter_upwards [support w [j, k] hw (by simp), support w [k] hw (by simp),
                support w [j] hw (by simp), support w [] hw (by simp)] with z hjk hk hj h0 hs'
              simp [G, cuspGaugeJet_two, hjk hs', hk hs', hj hs', h0 hs']
    refine ⟨G, ?_, hGsupport, hG, ?_⟩
    · intro z
      rfl
    · have hn := mixed_cusp_norm ζ s₀ hs U hU support
      have hDmix : 1 + 4 ≤ D := by dsimp [D]; linarith
      have hbase : 0 ≤ 1000 * (1 + Real.exp (|ζ| * s₀) ^ 2) * (1 + ζ ^ 4) := by positivity
      exact hn.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hDmix hbase) (mixedJetNormSq_nonneg _ _ _))

namespace LogShellTrace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem angCoeff_radial_euler
    [CompleteSpace H] {R : ℝ} {u v : Phys → H}
    (hu : LocallyIntegrableOn u (ball 0 R \ {0}) volume)
    (hv : LocallyIntegrableOn v (ball 0 R \ {0}) volume)
    (hweak : ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ ball 0 R \ {0} →
      (∫ x, (fderiv ℝ φ x x + 3 * φ x) • u x) = -∫ x, φ x • v x)
    (k : SphIdx) (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ Ioo 0 R) :
    (∫ r, deriv ψ r • angCoeff k u r) = -∫ r, ψ r • (r⁻¹ • angCoeff k v r) := by
  let p := Ypoly k
  have hp : p.IsHomogeneous k.1 := isHomogeneous_sphHarmPoly k.1 k.2
  let η (r : ℝ) := ψ r / r ^ (k.1 + 3)
  obtain ⟨hd, hcs, hsub⟩ := div_pow_radial_test hψ hc (hs.trans Ioo_subset_Ioi_self) (k.1 + 3)
  have hηsub : tsupport η ⊆ tsupport ψ := by
    apply closure_mono
    exact fun r hr hz => hr (by simp [η, hz])
  have hsub' : tsupport η ⊆ Ioo 0 R := hηsub.trans hs
  let Φ := radTest η p
  have hΦ : ContDiff ℝ ∞ Φ := contDiff_radTest hd (hsub) hcs p
  have hcΦ : HasCompactSupport Φ := hasCompactSupport_radTest (hsub) hcs p
  have hΦball : tsupport Φ ⊆ ball 0 R := by
    have incl : Function.support Φ ⊆ (fun x : Phys => ‖x‖) ⁻¹' tsupport η :=
      fun x hit => subset_tsupport η (left_ne_zero_of_mul hit)
    intro x hx
    exact mem_ball_zero_iff.mpr ((hsub' ((closure_minimal incl
      ((isClosed_tsupport η).preimage continuous_norm)) hx)).2)
  have hΦ0 : (0 : Phys) ∉ tsupport Φ := by
    apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [radial_eventually_zero (hsub) hcs] with x hx
    change η ‖x‖ * peval p x = 0
    exact mul_eq_zero.mpr (Or.inl hx)
  have hΦchart : tsupport Φ ⊆ ball 0 R \ {0} := fun x hx => ⟨hΦball hx, fun h0 => hΦ0 (h0 ▸ hx)⟩
  have hEuler (x : Phys) : fderiv ℝ Φ x x + 3 * Φ x =
      (deriv η ‖x‖ * ‖x‖ + (3 + k.1 : ℝ) * η ‖x‖) * peval p x := by
    have he := peval_euler hp x
    have hn := EuclideanSpace.real_norm_sq_eq x
    have ev : x = ∑ c : Fin 3, x c • EuclideanSpace.single c (1 : ℝ) := by
      ext c
      simp [Pi.single_apply]
    have hdir : fderiv ℝ Φ x x = ∑ c : Fin 3, x c * fderiv ℝ Φ x (EuclideanSpace.single c 1) := by
      calc
        fderiv ℝ Φ x x = fderiv ℝ Φ x (∑ c : Fin 3, x c • EuclideanSpace.single c (1 : ℝ)) :=
          congrArg (fderiv ℝ Φ x) ev
        _ = _ := by rw [map_sum]; simp only [map_smul, smul_eq_mul]
    have hscalar (c : Fin 3) : x c * fderiv ℝ Φ x (EuclideanSpace.single c 1) =
        (deriv η ‖x‖ * peval p x / ‖x‖) * (x c) ^ 2 +
          η ‖x‖ * (x c * peval (pderiv c p) x) := by
      rw [show fderiv ℝ Φ x (EuclideanSpace.single c 1) =
        deriv η ‖x‖ * (x c / ‖x‖) * peval p x + η ‖x‖ * peval (pderiv c p) x from
        fderiv_radTest hd (hsub) hcs p x c]
      ring
    rw [hdir]
    simp only [hscalar, Φ, radTest, Finset.sum_add_distrib, ← Finset.mul_sum, he, ← hn]
    field_simp
    ring
  let A := fun x => fderiv ℝ Φ x x + 3 * Φ x
  have hAcont : Continuous A :=
    ((hΦ.continuous_fderiv (by simp)).clm_apply continuous_id).add
      (continuous_const.mul hΦ.continuous)
  have hAsupp : tsupport A ⊆ tsupport Φ := by
    apply closure_minimal _ (isClosed_tsupport Φ)
    intro x hx
    by_contra hxΦ
    apply hx
    simp [A, fderiv_of_notMem_tsupport ℝ hxΦ, image_eq_zero_of_notMem_tsupport hxΦ]
  have hAc : HasCompactSupport A := hcΦ.of_isClosed_subset (isClosed_tsupport _) hAsupp
  have hL : Integrable (fun x => A x • u x) :=
    integrable_test_smul_on (H := H) hu hAcont hAc (hAsupp.trans hΦchart)
  have hV : Integrable (fun x => Φ x • v x) :=
    integrable_test_smul_on (H := H) hv hΦ.continuous hcΦ hΦchart
  have hw := hweak Φ hΦ hcΦ hΦchart
  have hn {r : ℝ} (hr : 0 < r) (ϑ : sphere (0 : Phys) 1) : ‖r • (ϑ : Phys)‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_eq_of_mem_sphere ϑ, mul_one]
  have hpoint {r : ℝ} (hr : 0 < r) :
      r ^ 2 * ((deriv η r * r + (3 + k.1 : ℝ) * η r) * r ^ k.1) = deriv ψ r := by
    have h := div_pow_radial_deriv hψ (k.1 + 3) hr
    change r ^ (k.1 + 3 + 1) * deriv η r + _ * r ^ (k.1 + 3) * η r = _ at h
    simp only [pow_add, pow_one, Nat.cast_add, Nat.cast_ofNat] at h
    apply (mul_left_cancel₀ hr.ne')
    linear_combination h
  have hscalar {r : ℝ} (hr : 0 < r) : r ^ 2 * (η r * r ^ k.1) = ψ r / r := by
    dsimp [η]
    field_simp
    ring
  have hleft (r : ℝ) (hr : r ∈ Ioi 0) :
      r ^ 2 • (∫ ϑ : sphere (0 : Phys) 1, A (r • (ϑ : Phys)) • u (r • (ϑ : Phys)) ∂sphMeasure) =
        deriv ψ r • angCoeff k u r := by
    simp only [A, hEuler, hn hr, peval_smul hp]
    rw [← integral_smul (𝕜 := ℝ), angCoeff, ← integral_smul (𝕜 := ℝ)]
    refine integral_congr_ae (G := H) (μ := sphMeasure) (ae_of_all _ fun ϑ => ?_)
    simp only [smul_smul]
    change _ • u _ = (deriv ψ r * peval p ϑ) • u _
    congr 1
    linear_combination peval p ϑ * hpoint hr
  have hright (r : ℝ) (hr : r ∈ Ioi 0) :
      r ^ 2 • (∫ ϑ : sphere (0 : Phys) 1, Φ (r • (ϑ : Phys)) • v (r • (ϑ : Phys)) ∂sphMeasure) =
        ψ r • (r⁻¹ • angCoeff k v r) := by
    simp only [Φ, radTest, hn hr, peval_smul hp]
    rw [← integral_smul (𝕜 := ℝ), angCoeff, ← integral_smul (𝕜 := ℝ),
      ← integral_smul (𝕜 := ℝ)]
    refine integral_congr_ae (G := H) (μ := sphMeasure) (ae_of_all _ fun ϑ => ?_)
    simp only [smul_smul]
    change _ • v _ = (ψ r * (r⁻¹ * peval p ϑ)) • v _
    congr 1
    have hs' := hscalar hr
    field_simp at hs' ⊢
    linear_combination peval p ϑ * hs'
  rw [integral_polar hL, integral_polar hV,
    setIntegral_congr_fun measurableSet_Ioi hleft, setIntegral_congr_fun measurableSet_Ioi hright] at hw
  have hleft0 (r : ℝ) (hr : r ∉ Ioi 0) : deriv ψ r • angCoeff k u r = 0 := by
    have hz : deriv ψ r = 0 := deriv_of_notMem_tsupport (fun h =>
      hr (Ioo_subset_Ioi_self (hs h)))
    rw [hz, zero_smul]
  have hright0 (r : ℝ) (hr : r ∉ Ioi 0) : ψ r • (r⁻¹ • angCoeff k v r) = 0 := by
    have hz : ψ r = 0 := image_eq_zero_of_notMem_tsupport (fun h => hr (Ioo_subset_Ioi_self (hs h)))
    rw [hz, zero_smul]
  rwa [setIntegral_eq_integral_of_forall_compl_eq_zero hleft0,
    setIntegral_eq_integral_of_forall_compl_eq_zero hright0] at hw

private theorem angCoeff_log_euler
    [CompleteSpace H] {R : ℝ} (hR : 0 < R) {u v : Phys → H}
    (hu : LocallyIntegrableOn u (ball 0 R \ {0}) volume)
    (hv : LocallyIntegrableOn v (ball 0 R \ {0}) volume)
    (hweak : ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ ball 0 R \ {0} →
      (∫ x, (fderiv ℝ φ x x + 3 * φ x) • u x) = -∫ x, φ x • v x)
    (k : SphIdx) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hφR : ∀ s ∈ tsupport φ, Real.exp s ∈ Ioo 0 R) :
    (∫ s, deriv φ s • angCoeff k u (Real.exp s)) =
      -∫ s, φ s • angCoeff k v (Real.exp s) := by
  let p := (Ioi (0 : ℝ)).indicator (φ ∘ Real.log)
  have hm := hc.image Real.continuous_exp
  have hsub : tsupport p ⊆ Real.exp '' tsupport φ := by
    apply closure_minimal _ hm.isClosed
    intro r hr
    by_cases h : 0 < r
    · refine ⟨Real.log r, subset_tsupport _ ?_, Real.exp_log h⟩
      change φ (Real.log r) ≠ 0
      change (Ioi (0 : ℝ)).indicator (φ ∘ Real.log) r ≠ 0 at hr
      simpa only [indicator_of_mem (show r ∈ Ioi (0 : ℝ) from h), Function.comp_apply] using hr
    · exfalso
      exact hr (indicator_of_notMem h _)
  have hpR : tsupport p ⊆ Ioo 0 R := hsub.trans (by
    rintro _ ⟨s, hs, rfl⟩
    exact hφR s hs)
  have hpI : tsupport p ⊆ Ioi 0 := hpR.trans Ioo_subset_Ioi_self
  have hp (r : ℝ) (hr : 0 < r) : p =ᶠ[𝓝 r] φ ∘ Real.log := by
    filter_upwards [isOpen_Ioi.mem_nhds (show r ∈ Ioi (0 : ℝ) from hr)] with t ht using indicator_of_mem ht _
  have hs : ContDiff ℝ ∞ p := by
    rw [contDiff_iff_contDiffAt]
    intro r
    by_cases hr : 0 < r
    · exact ((hφ.contDiffAt).comp r (Real.contDiffAt_log.mpr hr.ne')).congr_of_eventuallyEq (hp r hr)
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (Filter.mem_of_superset ((isClosed_tsupport p).isOpen_compl.mem_nhds (fun hx => hr (hpI hx)))
          fun _ hx => image_eq_zero_of_notMem_tsupport hx)
  have hcap : HasCompactSupport p := hm.of_isClosed_subset (isClosed_tsupport _) hsub
  have hd (r : ℝ) (hr : 0 < r) : deriv p r = deriv φ (Real.log r) * r⁻¹ :=
    (((hφ.differentiable (by simp) _).hasDerivAt.comp r
      (Real.hasDerivAt_log hr.ne')).congr_of_eventuallyEq (hp r hr)).deriv
  have h := angCoeff_radial_euler hu hv hweak k p hs hcap hpR
  have hL : (∫ r, deriv p r • angCoeff k u r) =
      ∫ s, deriv φ s • angCoeff k u (Real.exp s) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)) (fun r hr => by
      simp [image_eq_zero_of_notMem_tsupport fun hx => hr (hpI (tsupport_deriv_subset hx))]),
      ← integral_comp_exp]
    apply integral_congr_ae
    filter_upwards with s
    rw [hd _ (Real.exp_pos _), Real.log_exp, smul_smul, mul_comm (deriv φ s), ← mul_assoc,
      mul_inv_cancel₀ (Real.exp_ne_zero s), one_mul]
  have hV : (∫ r, p r • (r⁻¹ • angCoeff k v r)) =
      ∫ s, φ s • angCoeff k v (Real.exp s) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)) (fun r hr => by
      simp [p, indicator_of_notMem hr]), ← integral_comp_exp]
    apply integral_congr_ae
    filter_upwards with s
    simp only [p, indicator_of_mem (show Real.exp s ∈ Ioi (0 : ℝ) from Real.exp_pos s),
      Function.comp_apply, Real.log_exp, smul_smul]
    congr 1
    field_simp [Real.exp_ne_zero s]
  rw [hL, hV] at h
  exact h

end LogShellTrace

open LogShellTrace

end ThermalCrystals.Ground
