import ThermalCrystals.Ground.HarmonicTangent.Supported
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

noncomputable section
namespace ThermalCrystals.Ground.HarmonicTangent

open MeasureTheory Filter Topology Set
open scoped Laplacian ContDiff Convolution InnerProductSpace ENNReal Topology

attribute [local instance] Measure.Subtype.measureSpace

set_option maxHeartbeats 800000

local instance (R : ℝ) : IsFiniteMeasure (volume : Measure (Metric.closedBall (0 : Space) R)) := by
  constructor
  rw [Measure.Subtype.volume_univ measurableSet_closedBall.nullMeasurableSet]
  exact measure_closedBall_lt_top

def onBall {φ : Space → ℂ} (hφ : IsTest φ) (R : ℝ) (a : Space) : C(Metric.closedBall (0 : Space) R, ℂ) where
  toFun x := testTranslate φ a x
  continuous_toFun := (testTranslate_isTest (by assumption) a).1.continuous.comp continuous_subtype_val

lemma onBall_family_continuous {φ : Space → ℂ} (hφ : IsTest φ) (R : ℝ) :
    Continuous (onBall hφ R) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact hφ.1.continuous.comp ((continuous_subtype_val.comp continuous_snd).sub continuous_fst)

lemma onBall_family_integrable {φ : Space → ℂ} (hφ : IsTest φ) (θ : Mollifier)
    {δ : ℝ} (hδ : 0 < δ) (R : ℝ) :
    Integrable (fun a => θ.scaled δ a • onBall hφ R a) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact (θ.scale hδ).smooth.continuous.smul (onBall_family_continuous hφ R)
  · exact HasCompactSupport.smul_right (f := θ.scaled δ) (f' := onBall hφ R) (θ.scale hδ).compact

def ballToLp (R : ℝ) : C(Metric.closedBall (0 : Space) R, ℂ) →L[ℂ]
    Lp ℂ 2 (volume : Measure (Metric.closedBall (0 : Space) R)) :=
  ContinuousMap.toLp (E := ℂ) (p := 2)
    (μ := (volume : Measure (Metric.closedBall (0 : Space) R))) (𝕜 := ℂ)

lemma ballToLp_integral (R : ℝ) {f : Space → C(Metric.closedBall (0 : Space) R, ℂ)}
    (hf : Integrable f) : ballToLp R (∫ a, f a) = ∫ a, ballToLp R (f a) :=
  (ballToLp R).integral_comp_comm hf |>.symm

def mollifiedOnBall (θ : Mollifier) {δ : ℝ} (hδ : 0 < δ) {φ : Space → ℂ}
    (hφ : IsTest φ) (R : ℝ) :
    C(Metric.closedBall (0 : Space) R, ℂ) where
  toFun x := (θ.scaled δ ⋆ φ) x
  continuous_toFun := by
    change Continuous (((θ.scale hδ).profile ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) ∘
      Subtype.val)
    exact (HasCompactSupport.continuous_convolution_left (L := ContinuousLinearMap.lsmul ℝ ℝ)
        (θ.scale hδ).compact (θ.scale hδ).smooth.continuous
        hφ.1.continuous.locallyIntegrable).comp continuous_subtype_val

lemma mollifiedOnBall_isTest (θ : Mollifier) {δ : ℝ} (hδ : 0 < δ)
    {φ : Space → ℂ} (hφ : IsTest φ) : IsTest (θ.scaled δ ⋆ φ) := by
  refine ⟨(θ.scale hδ).compact.contDiff_convolution_left (L := ContinuousLinearMap.lsmul ℝ ℝ)
    (θ.scale hδ).smooth hφ.1.continuous.locallyIntegrable, ?_⟩
  exact HasCompactSupport.convolution (L := ContinuousLinearMap.lsmul ℝ ℝ)
    (θ.scale hδ).compact hφ.2

lemma mollifiedOnBall_eq_integral (θ : Mollifier) {δ : ℝ} (hδ : 0 < δ)
    {φ : Space → ℂ} (hφ : IsTest φ) (R : ℝ) :
    mollifiedOnBall θ hδ hφ R = ∫ a, θ.scaled δ a • onBall hφ R a := by
  apply ContinuousMap.ext
  intro x
  rw [ContinuousMap.integral_apply (μ := (volume : Measure Space))
    (onBall_family_integrable hφ θ hδ R) x]
  rfl

lemma mollifiedOnBall_mem (θ : Mollifier) {δ : ℝ} (hδ : 0 < δ)
    {φ : Space → ℂ} (hφ : IsTest φ) {R : ℝ}
    (hR : tsupport (θ.scaled δ ⋆ φ) ⊆ Metric.closedBall 0 R) :
    ∃ f : supportedTests (Metric.closedBall 0 R),
      f.1 = ballToLp R (mollifiedOnBall θ hδ hφ R) := by
  let g : Space → ℂ := θ.scaled δ ⋆ φ
  have hg : IsTest g := by
    refine ⟨?_, HasCompactSupport.convolution (L := ContinuousLinearMap.lsmul ℝ ℝ)
      (θ.scale hδ).compact hφ.2⟩
    exact (θ.scale hδ).compact.contDiff_convolution_left (L := ContinuousLinearMap.lsmul ℝ ℝ)
      (θ.scale hδ).smooth hφ.1.continuous.locallyIntegrable
  let f : supportedTests (Metric.closedBall 0 R) :=
    ⟨ballToLp R (mollifiedOnBall θ hδ hφ R), g, hg, hR, ?_⟩
  · exact ⟨f, rfl⟩
  · have hc := ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ)
      (μ := (volume : Measure (Metric.closedBall (0 : Space) R))) (mollifiedOnBall θ hδ hφ R)
    filter_upwards [hc] with x hx
    exact hx

lemma integral_smul_restrict_tsupport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (k : Space → ℝ) (f : Space → E) :
    (∫ a, k a • f a) = ∫ a in tsupport k, k a • f a := by
  rw [← integral_indicator (isClosed_tsupport _).measurableSet]
  apply integral_congr_ae
  filter_upwards with a
  by_cases ha : a ∈ tsupport k
  · rw [indicator_of_mem ha]
  · rw [indicator_of_notMem ha, image_eq_zero_of_notMem_tsupport ha, zero_smul]

lemma tangent_mollified_commutes {Λ : (Space → ℂ) → (Space → ℂ) → ℂ} (hΛ : IsTangentForm Λ)
    (θ : Mollifier) {δ : ℝ} (hδ : 0 < δ) {φ h : Space → ℂ} (hφ : IsTest φ) (hh : IsTest h)
    {R : ℝ} (hB : Bornology.IsBounded (Metric.closedBall (0 : Space) R))
    (hR : tsupport (θ.scaled δ ⋆ φ) ⊆ Metric.closedBall 0 R)
    (htrans : ∀ a ∈ tsupport (θ.scaled δ),
      tsupport (testTranslate φ a) ⊆ Metric.closedBall 0 R)
    (hhs : tsupport h ⊆ Metric.closedBall 0 R) :
    Λ (θ.scaled δ ⋆ φ) h = ∫ a, θ.scaled δ a • Λ (testTranslate φ a) h := by
  classical
  rw [integral_smul_restrict_tsupport]
  obtain ⟨L, hL⟩ := extendedTangent hΛ hh hB measurableSet_closedBall hhs
  letI : CompleteSpace (supportedClosure (Metric.closedBall (0 : Space) R)) := by
    unfold supportedClosure
    infer_instance
  obtain ⟨f, hf⟩ := mollifiedOnBall_mem θ hδ hφ hR
  let fa (a : Space) : supportedTests (Metric.closedBall 0 R) :=
    if ha : a ∈ tsupport (θ.scaled δ) then
      ⟨ballToLp R (onBall hφ R a), testTranslate φ a, testTranslate_isTest hφ a, htrans a ha, by
        have hc := ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ)
          (μ := (volume : Measure (Metric.closedBall (0 : Space) R))) (onBall hφ R a)
        filter_upwards [hc] with x hx
        exact hx⟩
    else 0
  have hLx (a : Space) (ha : a ∈ tsupport (θ.scaled δ)) :
      Λ (testTranslate φ a) h = L (supportedInclusion _ (fa a)) := by
    rw [hL (fa a)]
    simp only [fa, dif_pos ha]
    apply tangent_congr_of_ae hΛ measurableSet_closedBall hh (testTranslate_isTest hφ a)
      (supportedRep_test _) (htrans a ha) (supportedRep_support _)
    apply ae_restrict_of_subtype measurableSet_closedBall
      (testTranslate_isTest hφ a).1.continuous (supportedRep_test _).1.continuous
    have hc := ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ)
      (μ := (volume : Measure (Metric.closedBall (0 : Space) R))) (onBall hφ R a)
    filter_upwards [hc, supportedRep_ae (fa a)] with x hx₁ hx₂
    simp only [fa, dif_pos ha] at hx₂
    exact hx₁.symm.trans hx₂
  have hmain : Λ (θ.scaled δ ⋆ φ) h = Λ (supportedRep f) h := by
    apply tangent_congr_of_ae hΛ measurableSet_closedBall hh (mollifiedOnBall_isTest θ hδ hφ)
      (supportedRep_test f) hR (supportedRep_support f)
    apply ae_restrict_of_subtype measurableSet_closedBall
      (mollifiedOnBall_isTest θ hδ hφ).1.continuous (supportedRep_test f).1.continuous
    have hc := ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ)
      (μ := (volume : Measure (Metric.closedBall (0 : Space) R))) (mollifiedOnBall θ hδ hφ R)
    filter_upwards [hc, supportedRep_ae f] with x hx₁ hx₂
    rw [hf] at hx₂
    exact hx₁.symm.trans hx₂
  rw [hmain, ← hL f]
  have hfiLp : (supportedInclusion (Metric.closedBall 0 R) f).1 =
      ∫ a in tsupport (θ.scaled δ), θ.scaled δ a • ballToLp R (onBall hφ R a) := by
    have H : ballToLp R (mollifiedOnBall θ hδ hφ R) =
        ∫ a in tsupport (θ.scaled δ), θ.scaled δ a • ballToLp R (onBall hφ R a) := by
      rw [← integral_smul_restrict_tsupport]
      rw [mollifiedOnBall_eq_integral θ hδ hφ R]
      rw [ballToLp_integral R (onBall_family_integrable hφ θ hδ R)]
      simp
    exact hf.trans H
  have hfa : Integrable (fun a => θ.scaled δ a • supportedInclusion
      (Metric.closedBall 0 R) (fa a)) (volume.restrict (tsupport (θ.scaled δ))) := by
    apply ContinuousOn.integrableOn_compact (θ.scale hδ).compact
    apply (θ.scale hδ).smooth.continuous.continuousOn.smul
    rw [continuousOn_iff_continuous_restrict]
    apply continuous_induced_rng.2
    apply (((ballToLp R).continuous.comp (onBall_family_continuous hφ R)).comp
      continuous_subtype_val).congr
    intro a
    have ha : (a : Space) ∈ tsupport (θ.scaled δ) := a.property
    simp only [Function.comp_apply, Set.domRestrict, fa, supportedInclusion]
    rw [dif_pos ha]
    rfl
  have hfi : supportedInclusion (Metric.closedBall 0 R) f =
      ∫ a in tsupport (θ.scaled δ), θ.scaled δ a • supportedInclusion _ (fa a) := by
    apply Subtype.ext
    rw [hfiLp]
    calc
      _ = ∫ a in tsupport (θ.scaled δ), (supportedClosure (Metric.closedBall 0 R)).subtypeL
          (θ.scaled δ a • supportedInclusion _ (fa a)) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (isClosed_tsupport _).measurableSet] with a ha
        simp only [fa, dif_pos ha, Submodule.subtypeL_apply, Submodule.coe_smul_of_tower,
          supportedInclusion, Submodule.inclusion_apply]
        rfl
      _ = _ := (supportedClosure (Metric.closedBall 0 R)).subtypeL.integral_comp_comm
        (μ := volume.restrict (tsupport (θ.scaled δ))) hfa
  change L (supportedInclusion (Metric.closedBall 0 R) f) = _
  rw [hfi]
  rw [← L.integral_comp_comm (μ := volume.restrict (tsupport (θ.scaled δ))) hfa]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (isClosed_tsupport _).measurableSet] with a ha
  rw [L.map_smul_of_tower, ← hLx a ha]

end ThermalCrystals.Ground.HarmonicTangent
