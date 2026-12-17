import ThermalCrystals.Ground.HarmonicTangent.Invariance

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

lemma integral_complex_smul_restrict_tsupport {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (k : Space → ℂ) (f : Space → E) :
    (∫ a, k a • f a) = ∫ a in tsupport k, k a • f a := by
  rw [← integral_indicator (isClosed_tsupport _).measurableSet]
  apply integral_congr_ae
  filter_upwards with a
  by_cases ha : a ∈ tsupport k
  · rw [indicator_of_mem ha]
  · rw [indicator_of_notMem ha, image_eq_zero_of_notMem_tsupport ha, zero_smul]

def weightedOnBall (k : Space → ℂ) (hk : IsTest k) {φ : Space → ℂ}
    (hφ : IsTest φ) (R : ℝ) : C(Metric.closedBall (0 : Space) R, ℂ) where
  toFun x := (k ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] φ) x
  continuous_toFun := by
    exact (hk.2.continuous_convolution_left (ContinuousLinearMap.mul ℝ ℂ)
      hk.1.continuous hφ.1.continuous.locallyIntegrable).comp continuous_subtype_val

lemma weightedOnBall_isTest {k φ : Space → ℂ} (hk : IsTest k) (hφ : IsTest φ) :
    IsTest (k ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] φ) := by
  exact ⟨hk.2.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℂ)
    hk.1 hφ.1.continuous.locallyIntegrable,
    HasCompactSupport.convolution (L := ContinuousLinearMap.mul ℝ ℂ) hk.2 hφ.2⟩

lemma weightedOnBall_eq_integral {k φ : Space → ℂ} (hk : IsTest k) (hφ : IsTest φ) (R : ℝ) :
    weightedOnBall k hk hφ R = ∫ a, k a • onBall hφ R a := by
  have hi : Integrable (fun a => k a • onBall hφ R a) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact hk.1.continuous.smul (onBall_family_continuous hφ R)
    · exact HasCompactSupport.smul_right (f := k) (f' := onBall hφ R) hk.2
  apply ContinuousMap.ext
  intro x
  rw [ContinuousMap.integral_apply hi x]
  rfl

lemma weightedOnBall_mem {k φ : Space → ℂ} (hk : IsTest k) (hφ : IsTest φ) {R : ℝ}
    (hR : tsupport (k ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] φ) ⊆ Metric.closedBall 0 R) :
    ∃ f : supportedTests (Metric.closedBall 0 R), f.1 = ballToLp R (weightedOnBall k hk hφ R) := by
  let f : supportedTests (Metric.closedBall 0 R) :=
    ⟨ballToLp R (weightedOnBall k hk hφ R), _, weightedOnBall_isTest hk hφ, hR, ?_⟩
  · exact ⟨f, rfl⟩
  · have hc := ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ)
      (μ := (volume : Measure (Metric.closedBall (0 : Space) R))) (weightedOnBall k hk hφ R)
    filter_upwards [hc] with x hx
    exact hx

lemma tangent_convolution_commutes {Λ : (Space → ℂ) → (Space → ℂ) → ℂ} (hΛ : IsTangentForm Λ)
    {k φ h : Space → ℂ} (hk : IsTest k) (hφ : IsTest φ) (hh : IsTest h)
    {R : ℝ} (hR : tsupport (k ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] φ) ⊆ Metric.closedBall 0 R)
    (htrans : ∀ a ∈ tsupport k, tsupport (testTranslate φ a) ⊆ Metric.closedBall 0 R)
    (hhs : tsupport h ⊆ Metric.closedBall 0 R) :
    Λ (k ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] φ) h = ∫ a, k a • Λ (testTranslate φ a) h := by
  classical
  rw [integral_complex_smul_restrict_tsupport k]
  obtain ⟨L, hL⟩ := extendedTangent hΛ hh Metric.isBounded_closedBall measurableSet_closedBall hhs
  letI : CompleteSpace (supportedClosure (Metric.closedBall (0 : Space) R)) := by
    unfold supportedClosure
    infer_instance
  obtain ⟨f, hf⟩ := weightedOnBall_mem hk hφ hR
  let fa (a : Space) : supportedTests (Metric.closedBall 0 R) :=
    if ha : a ∈ tsupport k then
      ⟨ballToLp R (onBall hφ R a), testTranslate φ a, testTranslate_isTest hφ a, htrans a ha, by
        have hc := ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ)
          (μ := (volume : Measure (Metric.closedBall (0 : Space) R))) (onBall hφ R a)
        filter_upwards [hc] with x hx
        exact hx⟩
    else 0
  have hLx (a : Space) (ha : a ∈ tsupport k) :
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
  have hmain : Λ (k ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] φ) h = Λ (supportedRep f) h := by
    apply tangent_congr_of_ae hΛ measurableSet_closedBall hh (weightedOnBall_isTest hk hφ)
      (supportedRep_test f) hR (supportedRep_support f)
    apply ae_restrict_of_subtype measurableSet_closedBall
      (weightedOnBall_isTest hk hφ).1.continuous (supportedRep_test f).1.continuous
    have hc := ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ)
      (μ := (volume : Measure (Metric.closedBall (0 : Space) R))) (weightedOnBall k hk hφ R)
    filter_upwards [hc, supportedRep_ae f] with x hx₁ hx₂
    rw [hf] at hx₂
    exact hx₁.symm.trans hx₂
  rw [hmain, ← hL f]
  have hfiLp : (supportedInclusion (Metric.closedBall 0 R) f).1 =
      ∫ a in tsupport k, k a • ballToLp R (onBall hφ R a) := by
    have hi : Integrable (fun a => k a • onBall hφ R a) := by
      apply Continuous.integrable_of_hasCompactSupport
      · exact hk.1.continuous.smul (onBall_family_continuous hφ R)
      · exact HasCompactSupport.smul_right (f := k) (f' := onBall hφ R) hk.2
    have H : ballToLp R (weightedOnBall k hk hφ R) =
        ∫ a in tsupport k, k a • ballToLp R (onBall hφ R a) := by
      calc
        _ = ∫ a, k a • ballToLp R (onBall hφ R a) := by
          rw [weightedOnBall_eq_integral hk hφ R]
          rw [ballToLp_integral R hi]
          simp
        _ = _ := integral_complex_smul_restrict_tsupport k _
    exact hf.trans H
  have hfa : Integrable (fun a => k a • supportedInclusion (Metric.closedBall 0 R) (fa a))
      (volume.restrict (tsupport k)) := by
    apply ContinuousOn.integrableOn_compact hk.2
    apply hk.1.continuous.continuousOn.smul
    rw [continuousOn_iff_continuous_restrict]
    apply continuous_induced_rng.2
    apply (((ballToLp R).continuous.comp (onBall_family_continuous hφ R)).comp
      continuous_subtype_val).congr
    intro a
    have ha : (a : Space) ∈ tsupport k := a.property
    simp only [Function.comp_apply, Set.domRestrict, fa, supportedInclusion]
    rw [dif_pos ha]
    rfl
  have hfi : supportedInclusion (Metric.closedBall 0 R) f =
      ∫ a in tsupport k, k a • supportedInclusion _ (fa a) := by
    apply Subtype.ext
    rw [hfiLp]
    calc
      _ = ∫ a in tsupport k, (supportedClosure (Metric.closedBall 0 R)).subtypeL
          (k a • supportedInclusion _ (fa a)) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (isClosed_tsupport _).measurableSet] with a ha
        simp only [fa, dif_pos ha, Submodule.subtypeL_apply, Submodule.coe_smul,
          supportedInclusion]
        rfl
      _ = _ := (supportedClosure (Metric.closedBall 0 R)).subtypeL.integral_comp_comm
        (μ := volume.restrict (tsupport k)) hfa
  change L (supportedInclusion (Metric.closedBall 0 R) f) = _
  rw [hfi]
  rw [← L.integral_comp_comm (μ := volume.restrict (tsupport k)) hfa]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (isClosed_tsupport _).measurableSet] with a ha
  rw [map_smul, ← hLx a ha]

end ThermalCrystals.Ground.HarmonicTangent
