import ThermalCrystals.Ground.HarmonicTangent.MollifierCommute
import ThermalCrystals.Ground.HarmonicTangent.Kernel

noncomputable section
namespace ThermalCrystals.Ground.HarmonicTangent

open MeasureTheory Filter Topology Set
open scoped Laplacian ContDiff Convolution InnerProductSpace ENNReal Topology

lemma Mollifier.scaled_one (θ : Mollifier) : θ.scaled 1 = θ.profile := by
  funext x
  simp [Mollifier.scaled]

lemma tangent_mollifier_left {Λ : (Space → ℂ) → (Space → ℂ) → ℂ} (hΛ : IsTangentForm Λ)
    (harm : ∀ φ h, IsTest φ → IsTest h → Λ (Δ φ) h = 0 ∧ Λ φ (Δ h) = 0)
    (θ : Mollifier) {δ : ℝ} (hδ : 0 < δ) {φ h : Space → ℂ} (hφ : IsTest φ) (hh : IsTest h) :
    Λ (θ.scaled δ ⋆ φ) h = Λ φ h := by
  obtain ⟨Rφ, hRφ⟩ := hφ.2.isCompact.isBounded.subset_closedBall (0 : Space)
  obtain ⟨Rh, hRh⟩ := hh.2.isCompact.isBounded.subset_closedBall (0 : Space)
  obtain ⟨S, hS⟩ := (θ.scale hδ).compact.isCompact.isBounded.subset_closedBall (0 : Space)
  let A := max Rφ 0
  let B := max S 0
  let T := max Rh 0
  let R := A + B + T
  have hA : 0 ≤ A := le_max_right _ _
  have hB : 0 ≤ B := le_max_right _ _
  have hT : 0 ≤ T := le_max_right _ _
  have hφA : tsupport φ ⊆ Metric.closedBall 0 A :=
    hRφ.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  have hθB : tsupport (θ.scaled δ) ⊆ Metric.closedBall 0 B :=
    hS.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  have hhR : tsupport h ⊆ Metric.closedBall 0 R :=
    hRh.trans (Metric.closedBall_subset_closedBall (by
      have hRhT : Rh ≤ T := le_max_left _ _
      dsimp [R]
      linarith))
  have htrans (a : Space) (ha : a ∈ tsupport (θ.scaled δ)) :
      tsupport (testTranslate φ a) ⊆ Metric.closedBall 0 R := by
    have ha' : ‖a‖ ≤ B := by
      have := hθB ha
      simpa [Metric.mem_closedBall, dist_zero_right] using this
    exact (testTranslate_support_of_norm hφA ha').trans
      (Metric.closedBall_subset_closedBall (by dsimp [R]; linarith))
  have hconv : tsupport (θ.scaled δ ⋆ φ) ⊆ Metric.closedBall 0 R := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    have hx' := support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ) hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hx'
    have haθ : a ∈ tsupport (θ.scaled δ) := subset_closure ha
    have hbφ : b ∈ tsupport φ := subset_closure hb
    have haB : ‖a‖ ≤ B := by
      have := hθB haθ
      simpa [Metric.mem_closedBall, dist_zero_right] using this
    have hbA : ‖b‖ ≤ A := by
      have := hφA hbφ
      simpa [Metric.mem_closedBall, dist_zero_right] using this
    have hn : ‖a + b‖ ≤ A + B := (norm_add_le _ _).trans (by linarith)
    have hnR : ‖a + b‖ ≤ R := by dsimp [R]; linarith
    simpa [Metric.mem_closedBall, dist_zero_right] using hnR
  rw [tangent_mollified_commutes hΛ θ hδ hφ hh Metric.isBounded_closedBall hconv htrans hhR]
  have hu : ContDiff ℝ 2 (fun a => Λ (testTranslate φ a) h) :=
    contDiff_two_tangentTranslate hΛ hφ hh
  have hharm := harmonic_tangentTranslate hΛ harm hφ hh
  have hl (a : Space) : (Δ (fun b => Λ (testTranslate φ b) h)) a = 0 :=
    (hharm a (mem_univ a)).2.self_of_nhds
  simpa [Mollifier.scale, testTranslate_zero] using
    (mollifier_reproduction_complex hu hl (θ.scale hδ) 0 1)

lemma tangent_mollifier_right {Λ : (Space → ℂ) → (Space → ℂ) → ℂ} (hΛ : IsTangentForm Λ)
    (harm : ∀ φ h, IsTest φ → IsTest h → Λ (Δ φ) h = 0 ∧ Λ φ (Δ h) = 0)
    (θ : Mollifier) {δ : ℝ} (hδ : 0 < δ) {φ h : Space → ℂ} (hφ : IsTest φ) (hh : IsTest h) :
    Λ φ (θ.scaled δ ⋆ h) = Λ φ h := by
  rw [hΛ.herm (θ.scaled δ ⋆ h) φ (mollifiedOnBall_isTest θ hδ hh) hφ,
    tangent_mollifier_left hΛ harm θ hδ hh hφ, ← hΛ.herm h φ hh hφ]

lemma tangent_pair_double {Λ : (Space → ℂ) → (Space → ℂ) → ℂ} (hΛ : IsTangentForm Λ)
    (harm : ∀ φ h, IsTest φ → IsTest h → Λ (Δ φ) h = 0 ∧ Λ φ (Δ h) = 0)
    (θ κ : Mollifier) (ξ ζ : Space) :
    Λ (θ.test ξ) (θ.test ζ) =
      Λ (κ.profile ⋆ θ.test ξ) (κ.profile ⋆ θ.test ζ) := by
  have hδ : (0 : ℝ) < 1 := zero_lt_one
  calc
    _ = Λ (θ.test ξ) (κ.scaled 1 ⋆ θ.test ζ) :=
      (tangent_mollifier_right hΛ harm κ hδ (θ.test_isTest ξ) (θ.test_isTest ζ)).symm
    _ = Λ (κ.scaled 1 ⋆ θ.test ξ) (κ.scaled 1 ⋆ θ.test ζ) :=
      (tangent_mollifier_left hΛ harm κ hδ (θ.test_isTest ξ)
        (mollifiedOnBall_isTest κ hδ (θ.test_isTest ζ))).symm
    _ = _ := by simp only [Mollifier.scaled_one]

lemma mollifier_test_convolution_swap (θ κ : Mollifier) (ξ : Space) :
    θ.profile ⋆ κ.test ξ = κ.profile ⋆ θ.test ξ := by
  funext x
  rw [convolution_eq_swap]
  change (∫ y, (θ.profile (x - y) : ℂ) * κ.profile (y - ξ)) =
    ∫ y, (κ.profile y : ℂ) * θ.profile (x - y - ξ)
  calc
    _ = ∫ y, (θ.profile (x - (y + ξ)) : ℂ) * κ.profile (y + ξ - ξ) :=
      (integral_add_right_eq_self (fun y => (θ.profile (x - y) : ℂ) *
        κ.profile (y - ξ)) ξ).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      simp only [add_sub_cancel_right, sub_add_eq_sub_sub]
      ring

lemma tangentKernel_mollifier_independent {Λ : (Space → ℂ) → (Space → ℂ) → ℂ}
    (hΛ : IsTangentForm Λ)
    (harm : ∀ φ h, IsTest φ → IsTest h → Λ (Δ φ) h = 0 ∧ Λ φ (Δ h) = 0)
    (θ θ' : Mollifier) (ξ ζ : Space) :
    Λ (θ'.test ξ) (θ'.test ζ) = tangentKernel θ Λ ξ ζ := by
  change Λ (θ'.test ξ) (θ'.test ζ) = Λ (θ.test ξ) (θ.test ζ)
  calc
    _ = Λ (θ.profile ⋆ θ'.test ξ) (θ.profile ⋆ θ'.test ζ) :=
      tangent_pair_double hΛ harm θ' θ ξ ζ
    _ = Λ (θ'.profile ⋆ θ.test ξ) (θ'.profile ⋆ θ.test ζ) := by
      rw [mollifier_test_convolution_swap θ θ' ξ, mollifier_test_convolution_swap θ θ' ζ]
    _ = _ := (tangent_pair_double hΛ harm θ θ' ξ ζ).symm

lemma tangentKernel_scaled_test {Λ : (Space → ℂ) → (Space → ℂ) → ℂ}
    (hΛ : IsTangentForm Λ)
    (harm : ∀ φ h, IsTest φ → IsTest h → Λ (Δ φ) h = 0 ∧ Λ φ (Δ h) = 0)
    (θ θ' : Mollifier) {δ : ℝ} (hδ : 0 < δ) (ξ ζ : Space) :
    Λ (fun x => (θ'.scaled δ (x - ξ) : ℂ)) (fun x => (θ'.scaled δ (x - ζ) : ℂ)) =
      tangentKernel θ Λ ξ ζ := by
  exact tangentKernel_mollifier_independent hΛ harm θ (θ'.scale hδ) ξ ζ

lemma tangentKernel_mean_value {Λ : (Space → ℂ) → (Space → ℂ) → ℂ} (hΛ : IsTangentForm Λ)
    (harm : ∀ φ h, IsTest φ → IsTest h → Λ (Δ φ) h = 0 ∧ Λ φ (Δ h) = 0)
    (θ θ' : Mollifier) {δ : ℝ} (hδ : 0 < δ) (ξ ζ : Space) :
    tangentKernel θ Λ ξ ζ =
      ∫ x, (θ'.scaled δ (x - ξ) : ℂ) * tangentKernel θ Λ x ζ := by
  let κ := θ'.scale hδ
  have hu : ContDiff ℝ 2 (fun a => Λ (testTranslate (κ.test 0) a) (κ.test ζ)) :=
    contDiff_two_tangentTranslate hΛ (κ.test_isTest 0) (κ.test_isTest ζ)
  have hharm := harmonic_tangentTranslate hΛ harm (κ.test_isTest 0) (κ.test_isTest ζ)
  have hl (a : Space) : (Δ (fun b => Λ (testTranslate (κ.test 0) b) (κ.test ζ))) a = 0 :=
    (hharm a (mem_univ a)).2.self_of_nhds
  have hrep := mollifier_reproduction_complex hu hl κ ξ 1
  have hbase (a : Space) : testTranslate (κ.test 0) a = κ.test a := by
    funext x
    simp [testTranslate, Mollifier.test]
  calc
    tangentKernel θ Λ ξ ζ = Λ (κ.test ξ) (κ.test ζ) :=
      (tangentKernel_mollifier_independent hΛ harm θ κ ξ ζ).symm
    _ = ∫ a, κ.profile a • Λ (testTranslate (κ.test 0) (ξ + a)) (κ.test ζ) := by
      simpa only [one_smul, hbase] using hrep.symm
    _ = ∫ a, (κ.profile a : ℂ) * tangentKernel θ Λ (ξ + a) ζ := by
      apply integral_congr_ae
      filter_upwards with a
      rw [hbase, tangentKernel_mollifier_independent hΛ harm θ κ (ξ + a) ζ]
      rfl
    _ = ∫ x, (κ.profile (x - ξ) : ℂ) * tangentKernel θ Λ x ζ := by
      have ht := integral_sub_right_eq_self (μ := volume)
        (fun x => (κ.profile x : ℂ) * tangentKernel θ Λ (ξ + x) ζ) ξ
      calc
        _ = ∫ x, (κ.profile (x - ξ) : ℂ) * tangentKernel θ Λ (ξ + (x - ξ)) ζ := ht.symm
        _ = _ := by
          apply integral_congr_ae
          filter_upwards with x
          congr 2
          abel

end ThermalCrystals.Ground.HarmonicTangent
