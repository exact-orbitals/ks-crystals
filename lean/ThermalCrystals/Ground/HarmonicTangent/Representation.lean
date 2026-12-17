import ThermalCrystals.Ground.HarmonicTangent.ConvolutionCommute

noncomputable section
namespace ThermalCrystals.Ground.HarmonicTangent

open MeasureTheory Filter Topology Set
open scoped Laplacian ContDiff Convolution InnerProductSpace ENNReal Topology

set_option maxHeartbeats 800000

lemma tsupport_convolution_mul_subset {k φ : Space → ℂ} {A B : ℝ}
    (hk : tsupport k ⊆ Metric.closedBall 0 A) (hφ : tsupport φ ⊆ Metric.closedBall 0 B) :
    tsupport (k ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] φ) ⊆ Metric.closedBall 0 (A + B) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  have hx' := support_convolution_subset (ContinuousLinearMap.mul ℝ ℂ) hx
  obtain ⟨a, ha, b, hb, rfl⟩ := hx'
  have ha' : a ∈ tsupport k := subset_closure ha
  have hb' : b ∈ tsupport φ := subset_closure hb
  have haA : ‖a‖ ≤ A := by
    have := hk ha'
    simpa [Metric.mem_closedBall, dist_zero_right] using this
  have hbB : ‖b‖ ≤ B := by
    have := hφ hb'
    simpa [Metric.mem_closedBall, dist_zero_right] using this
  have hn : ‖a + b‖ ≤ A + B := (norm_add_le _ _).trans (by linarith)
  simpa [Metric.mem_closedBall, dist_zero_right] using hn

lemma mollifier_convolution_swap (θ : Mollifier) {δ : ℝ} (hδ : 0 < δ) (φ : Space → ℂ) :
    θ.scaled δ ⋆ φ = φ ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] (θ.scale hδ).test 0 := by
  funext x
  rw [convolution_eq_swap]
  apply integral_congr_ae
  filter_upwards with y
  simp [Mollifier.test, Mollifier.scale, Complex.real_smul, mul_comm]

lemma tangent_convolution_commutes_right {Λ : (Space → ℂ) → (Space → ℂ) → ℂ}
    (hΛ : IsTangentForm Λ) {k φ h : Space → ℂ} (hk : IsTest k) (hφ : IsTest φ) (hh : IsTest h)
    {R : ℝ} (hR : tsupport (k ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] φ) ⊆ Metric.closedBall 0 R)
    (htrans : ∀ a ∈ tsupport k, tsupport (testTranslate φ a) ⊆ Metric.closedBall 0 R)
    (hhs : tsupport h ⊆ Metric.closedBall 0 R) :
    Λ h (k ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] φ) =
      ∫ a, starRingEnd ℂ (k a) * Λ h (testTranslate φ a) := by
  rw [hΛ.herm (k ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] φ) h (weightedOnBall_isTest hk hφ) hh,
    tangent_convolution_commutes hΛ hk hφ hh hR htrans hhs, ← integral_conj]
  apply integral_congr_ae
  filter_upwards with a
  rw [hΛ.herm (testTranslate φ a) h (testTranslate_isTest hφ a) hh]
  simp [smul_eq_mul]

lemma tangentKernel_representation {Λ : (Space → ℂ) → (Space → ℂ) → ℂ} (hΛ : IsTangentForm Λ)
    (harm : ∀ φ h, IsTest φ → IsTest h → Λ (Δ φ) h = 0 ∧ Λ φ (Δ h) = 0)
    (θ θ' : Mollifier) {δ : ℝ} (hδ : 0 < δ) {φ h : Space → ℂ} (hφ : IsTest φ) (hh : IsTest h) :
    Λ φ h = ∫ ξ, ∫ ζ, φ ξ * starRingEnd ℂ (h ζ) * tangentKernel θ Λ ξ ζ := by
  let κ := θ'.scale hδ
  obtain ⟨A₀, hA₀⟩ := hφ.2.isCompact.isBounded.subset_closedBall (0 : Space)
  obtain ⟨T₀, hT₀⟩ := hh.2.isCompact.isBounded.subset_closedBall (0 : Space)
  obtain ⟨B₀, hB₀⟩ := κ.compact.isCompact.isBounded.subset_closedBall (0 : Space)
  let A := max A₀ 0
  let T := max T₀ 0
  let B := max B₀ 0
  have hA : 0 ≤ A := le_max_right _ _
  have hT : 0 ≤ T := le_max_right _ _
  have hB : 0 ≤ B := le_max_right _ _
  have hφA : tsupport φ ⊆ Metric.closedBall 0 A :=
    hA₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  have hhT : tsupport h ⊆ Metric.closedBall 0 T :=
    hT₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  have hκB : tsupport κ.profile ⊆ Metric.closedBall 0 B :=
    hB₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  have hκ0B : tsupport (κ.test 0) ⊆ Metric.closedBall 0 B := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    apply hκB
    by_contra hn
    apply hx
    simp [Mollifier.test, image_eq_zero_of_notMem_tsupport hn]
  let R := A + B + T
  have hconvφ : tsupport (φ ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] κ.test 0) ⊆
      Metric.closedBall 0 R :=
    (tsupport_convolution_mul_subset hφA hκ0B).trans
      (Metric.closedBall_subset_closedBall (by dsimp [R]; linarith))
  have hconvh : tsupport (h ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] κ.test 0) ⊆
      Metric.closedBall 0 R :=
    (tsupport_convolution_mul_subset hhT hκ0B).trans
      (Metric.closedBall_subset_closedBall (by dsimp [R]; linarith))
  have htrans (a : Space) (ha : a ∈ tsupport φ) :
      tsupport (testTranslate (κ.test 0) a) ⊆ Metric.closedBall 0 R := by
    have haA : ‖a‖ ≤ A := by
      have := hφA ha
      simpa [Metric.mem_closedBall, dist_zero_right] using this
    exact (testTranslate_support_of_norm hκ0B haA).trans
      (Metric.closedBall_subset_closedBall (by dsimp [R]; linarith))
  have hbase (a : Space) : testTranslate (κ.test 0) a = κ.test a := by
    funext x
    simp [testTranslate, Mollifier.test]
  have hleft := tangent_convolution_commutes hΛ hφ (κ.test_isTest 0)
    (weightedOnBall_isTest hh (κ.test_isTest 0)) hconvφ htrans hconvh
  have hright (ξ : Space) :
      Λ (κ.test ξ) (h ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] κ.test 0) =
        ∫ ζ, starRingEnd ℂ (h ζ) * tangentKernel θ Λ ξ ζ := by
    let S := B + T + ‖ξ‖
    have hconvS : tsupport (h ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] κ.test 0) ⊆
        Metric.closedBall 0 S :=
      (tsupport_convolution_mul_subset hhT hκ0B).trans
        (Metric.closedBall_subset_closedBall (by dsimp [S]; linarith [norm_nonneg ξ]))
    have htransS (a : Space) (ha : a ∈ tsupport h) :
        tsupport (testTranslate (κ.test 0) a) ⊆ Metric.closedBall 0 S := by
      have haT : ‖a‖ ≤ T := by
        have := hhT ha
        simpa [Metric.mem_closedBall, dist_zero_right] using this
      exact (testTranslate_support_of_norm hκ0B haT).trans
        (Metric.closedBall_subset_closedBall (by dsimp [S]; linarith [norm_nonneg ξ]))
    have hξS : tsupport (κ.test ξ) ⊆ Metric.closedBall 0 S := by
      rw [← hbase ξ]
      exact (testTranslate_support_of_norm hκ0B (le_refl ‖ξ‖)).trans
        (Metric.closedBall_subset_closedBall (by dsimp [S]; linarith [norm_nonneg ξ]))
    calc
      _ = ∫ ζ, starRingEnd ℂ (h ζ) * Λ (κ.test ξ) (κ.test ζ) := by
        simpa only [hbase] using tangent_convolution_commutes_right hΛ hh (κ.test_isTest 0)
          (κ.test_isTest ξ) hconvS htransS hξS
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with ζ
        rw [tangentKernel_mollifier_independent hΛ harm θ κ ξ ζ]
  calc
    Λ φ h = Λ (φ ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] κ.test 0)
        (h ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] κ.test 0) := by
      symm
      calc
        _ = Λ (θ'.scaled δ ⋆ φ) (θ'.scaled δ ⋆ h) := by
          rw [mollifier_convolution_swap θ' hδ, mollifier_convolution_swap θ' hδ]
        _ = Λ φ (θ'.scaled δ ⋆ h) := tangent_mollifier_left hΛ harm θ' hδ hφ
          (mollifiedOnBall_isTest θ' hδ hh)
        _ = Λ φ h := tangent_mollifier_right hΛ harm θ' hδ hφ hh
    _ = ∫ ξ, φ ξ • Λ (κ.test ξ) (h ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] κ.test 0) := by
      simpa only [hbase] using hleft
    _ = ∫ ξ, φ ξ • ∫ ζ, starRingEnd ℂ (h ζ) * tangentKernel θ Λ ξ ζ := by
      apply integral_congr_ae
      filter_upwards with ξ
      rw [hright]
    _ = _ := by
      simp only [smul_eq_mul, ← integral_const_mul, mul_assoc]

end ThermalCrystals.Ground.HarmonicTangent
