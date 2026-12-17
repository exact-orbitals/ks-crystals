import ThermalCrystals.Ground.HarmonicTangent.BallBound
import ThermalCrystals.Ground.HarmonicTangent.ComplexPolynomial
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Funext

noncomputable section
namespace ThermalCrystals.Ground.HarmonicTangent

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped Laplacian ContDiff Convolution InnerProductSpace ENNReal Topology BigOperators

set_option maxHeartbeats 800000

lemma tangentKernel_diag_nonneg {Λ : (Space → ℂ) → (Space → ℂ) → ℂ} (hΛ : IsTangentForm Λ)
    (θ : Mollifier) (x : Space) : 0 ≤ (tangentKernel θ Λ x x).re :=
  (hΛ.pos (θ.test x) (θ.test_isTest x)).2

lemma tangentKernel_diag_im {Λ : (Space → ℂ) → (Space → ℂ) → ℂ} (hΛ : IsTangentForm Λ)
    (θ : Mollifier) (x : Space) : (tangentKernel θ Λ x x).im = 0 :=
  (hΛ.pos (θ.test x) (θ.test_isTest x)).1

lemma tangentKernel_harmonic_left {Λ : (Space → ℂ) → (Space → ℂ) → ℂ} (hΛ : IsTangentForm Λ)
    (harm : ∀ φ h, IsTest φ → IsTest h → Λ (Δ φ) h = 0 ∧ Λ φ (Δ h) = 0)
    (θ : Mollifier) (ζ : Space) : HarmonicOnNhd (fun ξ => tangentKernel θ Λ ξ ζ) Set.univ := by
  have h := harmonic_tangentTranslate hΛ harm (θ.test_isTest 0) (θ.test_isTest ζ)
  have hbase (a : Space) : testTranslate (θ.test 0) a = θ.test a := by
    funext x
    simp [testTranslate, Mollifier.test]
  change HarmonicOnNhd (fun ξ => Λ (θ.test ξ) (θ.test ζ)) Set.univ
  simpa only [hbase] using h

lemma tangentKernel_pos_two {Λ : (Space → ℂ) → (Space → ℂ) → ℂ} (hΛ : IsTangentForm Λ)
    (θ : Mollifier) (x y : Space) (c : ℂ) :
    0 ≤ ((tangentKernel θ Λ x x).re + (starRingEnd ℂ c * tangentKernel θ Λ x y).re +
      (c * tangentKernel θ Λ y x).re +
      (c * starRingEnd ℂ c * tangentKernel θ Λ y y).re) := by
  have hp := tangentKernel_pos hΛ θ 2 ![1, c] ![x, y]
  convert hp.1 using 1 <;> simp [Fin.sum_univ_two] <;> ring

lemma tangentKernel_quadratic_bound {Λ : (Space → ℂ) → (Space → ℂ) → ℂ}
    (hΛ : IsTangentForm Λ) (θ : Mollifier) (x y : Space) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (tangentKernel θ Λ x x).re - 2 * t * ‖tangentKernel θ Λ x y‖ ^ 2 +
      t ^ 2 * (tangentKernel θ Λ y y).re * ‖tangentKernel θ Λ x y‖ ^ 2 := by
  let z := tangentKernel θ Λ x y
  let c : ℂ := -(t : ℂ) * z
  have hp := tangentKernel_pos_two hΛ θ x y c
  rw [tangentKernel_herm hΛ θ x y] at hp
  have hreal (w : Space) : tangentKernel θ Λ w w = ((tangentKernel θ Λ w w).re : ℂ) := by
    apply Complex.ext
    · simp
    · simp [tangentKernel_diag_im hΛ θ]
  rw [hreal x, hreal y] at hp
  dsimp [c, z] at hp
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im] at hp
  have hn : ‖tangentKernel θ Λ x y‖ ^ 2 =
      (tangentKernel θ Λ x y).re ^ 2 + (tangentKernel θ Λ x y).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hn]
  convert hp using 1 <;> ring

lemma tangentKernel_norm_sq_le_diagonal {Λ : (Space → ℂ) → (Space → ℂ) → ℂ}
    (hΛ : IsTangentForm Λ) (θ : Mollifier) (x y : Space) :
    ‖tangentKernel θ Λ x y‖ ^ 2 ≤
      (tangentKernel θ Λ x x).re * (tangentKernel θ Λ y y).re := by
  let dx := (tangentKernel θ Λ x x).re
  let dy := (tangentKernel θ Λ y y).re
  let N := ‖tangentKernel θ Λ x y‖ ^ 2
  have hdx : 0 ≤ dx := tangentKernel_diag_nonneg hΛ θ x
  have hdy : 0 ≤ dy := tangentKernel_diag_nonneg hΛ θ y
  have hN : 0 ≤ N := sq_nonneg _
  by_cases hdy0 : dy = 0
  · have hq (t : ℝ) (ht : 0 ≤ t) : 0 ≤ dx - 2 * t * N + t ^ 2 * dy * N :=
      tangentKernel_quadratic_bound hΛ θ x y ht
    by_contra hn
    have hNne : N ≠ 0 := by
      intro hzero
      apply hn
      change N ≤ dx * dy
      rw [hzero]
      exact mul_nonneg hdx hdy
    have hNpos : 0 < N := lt_of_le_of_ne hN (Ne.symm hNne)
    let t := (dx + 1) / (2 * N)
    have ht : 0 ≤ t := by positivity
    have h := hq t ht
    dsimp [t] at h
    rw [hdy0] at h
    field_simp [hNpos.ne'] at h
    nlinarith
  · have hdypos : 0 < dy := lt_of_le_of_ne hdy (Ne.symm hdy0)
    have hq := tangentKernel_quadratic_bound hΛ θ x y (t := 1 / dy) (by positivity)
    dsimp [dx, dy, N] at hq ⊢
    have hq' := mul_nonneg hq hdy
    have heq : ((tangentKernel θ Λ x x).re - 2 * (1 / (tangentKernel θ Λ y y).re) *
        ‖tangentKernel θ Λ x y‖ ^ 2 + (1 / (tangentKernel θ Λ y y).re) ^ 2 *
        (tangentKernel θ Λ y y).re * ‖tangentKernel θ Λ x y‖ ^ 2) *
        (tangentKernel θ Λ y y).re =
        (tangentKernel θ Λ x x).re * (tangentKernel θ Λ y y).re -
          ‖tangentKernel θ Λ x y‖ ^ 2 := by
      field_simp [hdypos.ne']
      ring_nf
      rw [show (tangentKernel θ Λ y y).re * ‖tangentKernel θ Λ x y‖ ^ 2 *
          (tangentKernel θ Λ y y).re⁻¹ = ‖tangentKernel θ Λ x y‖ ^ 2 *
          ((tangentKernel θ Λ y y).re * (tangentKernel θ Λ y y).re⁻¹) by ring]
      rw [mul_inv_cancel₀ hdypos.ne', mul_one]
    rw [heq] at hq'
    nlinarith

lemma weighted_sq_integral_le {w f : Space → ℝ} (hwm : Measurable w) (hfm : Measurable f)
    (hw : Integrable w) (hwf : Integrable (fun x => w x * f x))
    (hwf2 : Integrable (fun x => w x * f x ^ 2))
    (hw0 : ∀ x, 0 ≤ w x) (hmass : ∫ x, w x = 1) :
    (∫ x, w x * f x) ^ 2 ≤ ∫ x, w x * f x ^ 2 := by
  let μ := volume.withDensity (fun x => ENNReal.ofReal (w x))
  have hprob : IsProbabilityMeasure μ := by
    constructor
    rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    change (∫⁻ x, ENNReal.ofReal (w x)) = 1
    rw [← ofReal_integral_eq_lintegral_ofReal hw (ae_of_all _ hw0), hmass]
    simp
  letI : IsProbabilityMeasure μ := hprob
  have hfi : Integrable f μ := by
    apply (integrable_withDensity_iff_integrable_smul' hwm.ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))).2
    simpa only [ENNReal.toReal_ofReal (hw0 _), smul_eq_mul] using hwf
  have hgi : Integrable (fun x => f x ^ 2) μ := by
    apply (integrable_withDensity_iff_integrable_smul' hwm.ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))).2
    simpa only [ENNReal.toReal_ofReal (hw0 _), smul_eq_mul] using hwf2
  have hj := (even_two.convexOn_pow).map_integral_le (s := Set.univ)
    (continuous_pow 2).continuousOn isClosed_univ (ae_of_all _ (fun _ => mem_univ _)) hfi hgi
  have hIf : (∫ x, f x ∂μ) = ∫ x, w x * f x := by
    rw [integral_withDensity_eq_integral_toReal_smul hwm.ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
    apply integral_congr_ae
    filter_upwards with x
    simp [ENNReal.toReal_ofReal (hw0 x)]
  have hIf2 : (∫ x, f x ^ 2 ∂μ) = ∫ x, w x * f x ^ 2 := by
    rw [integral_withDensity_eq_integral_toReal_smul hwm.ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
    apply integral_congr_ae
    filter_upwards with x
    simp [ENNReal.toReal_ofReal (hw0 x)]
  rw [hIf, hIf2] at hj
  exact hj

lemma diagonal_le_integral_sqrt_sq {Λ : (Space → ℂ) → (Space → ℂ) → ℂ}
    (hΛ : IsTangentForm Λ)
    (harm : ∀ φ h, IsTest φ → IsTest h → Λ (Δ φ) h = 0 ∧ Λ φ (Δ h) = 0)
    (θ : Mollifier) {ρ : ℝ} (hρ : 0 < ρ) (ξ : Space) :
    (tangentKernel θ Λ ξ ξ).re ≤
      (∫ x, θ.scaled ρ (x - ξ) * Real.sqrt (tangentKernel θ Λ x x).re) ^ 2 := by
  let d := fun x => (tangentKernel θ Λ x x).re
  let w := fun x => θ.scaled ρ (x - ξ)
  have hdcont : Continuous d := tangentKernel_diagonal_continuous hΛ θ
  have hwcont : Continuous w := ((θ.scale hρ).smooth.continuous.comp
    (continuous_id.sub continuous_const))
  have hwcompact : HasCompactSupport w :=
    (θ.scale hρ).compact.comp_homeomorph (Homeomorph.addRight (-ξ))
  have hcomp : Continuous (fun x => (w x : ℂ) * tangentKernel θ Λ x ξ) := by
    exact (Complex.continuous_ofReal.comp hwcont).mul
      ((tangentKernel_continuous hΛ θ).comp (continuous_id.prodMk continuous_const))
  have hwc : HasCompactSupport (fun x => (w x : ℂ)) := by
    change HasCompactSupport (Complex.ofRealCLM ∘ w)
    exact hwcompact.comp_left rfl
  have hint : Integrable (fun x => (w x : ℂ) * tangentKernel θ Λ x ξ) :=
    hcomp.integrable_of_hasCompactSupport hwc.mul_right
  have hmean := tangentKernel_mean_value hΛ harm θ θ hρ ξ ξ
  have hC (x : Space) : ‖tangentKernel θ Λ x ξ‖ ≤ Real.sqrt (d x) * Real.sqrt (d ξ) := by
    have hb := tangentKernel_norm_sq_le_diagonal hΛ θ x ξ
    have hs := Real.sqrt_le_sqrt hb
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (tangentKernel_diag_nonneg hΛ θ x)] at hs
    exact hs
  have hIntNorm : Integrable (fun x => w x * ‖tangentKernel θ Λ x ξ‖) := by
    apply hint.norm.congr
    filter_upwards with x
    have hwNorm : ‖(w x : ℂ)‖ = w x := by
      rw [Complex.norm_real]
      exact Real.norm_of_nonneg ((θ.scale hρ).nonneg _)
    rw [norm_mul, hwNorm]
  have hmain : d ξ ≤ (∫ x, w x * Real.sqrt (d x)) * Real.sqrt (d ξ) := by
    calc
      d ξ ≤ ‖tangentKernel θ Λ ξ ξ‖ := Complex.re_le_norm _
      _ = ‖∫ x, (w x : ℂ) * tangentKernel θ Λ x ξ‖ := congrArg norm hmean
      _ ≤ ∫ x, ‖(w x : ℂ) * tangentKernel θ Λ x ξ‖ := norm_integral_le_integral_norm _
      _ = ∫ x, w x * ‖tangentKernel θ Λ x ξ‖ := by
        apply integral_congr_ae
        filter_upwards with x
        have hwNorm : ‖(w x : ℂ)‖ = w x := by
          rw [Complex.norm_real]
          exact Real.norm_of_nonneg ((θ.scale hρ).nonneg _)
        rw [norm_mul, hwNorm]
      _ ≤ ∫ x, w x * (Real.sqrt (d x) * Real.sqrt (d ξ)) := by
        apply integral_mono_ae
        · exact hIntNorm
        · exact Continuous.integrable_of_hasCompactSupport
            (hwcont.mul ((Real.continuous_sqrt.comp hdcont).mul continuous_const))
            hwcompact.mul_right
        · filter_upwards with x
          exact mul_le_mul_of_nonneg_left (hC x) ((θ.scale hρ).nonneg _)
      _ = (∫ x, w x * Real.sqrt (d x)) * Real.sqrt (d ξ) := by
        rw [← integral_mul_const]
        apply integral_congr_ae
        filter_upwards with x
        ring
  have hdξ : 0 ≤ d ξ := tangentKernel_diag_nonneg hΛ θ ξ
  change d ξ ≤ (∫ x, w x * Real.sqrt (d x)) ^ 2
  by_cases hz : d ξ = 0
  · rw [hz]
    positivity
  have hsξ : 0 < Real.sqrt (d ξ) := Real.sqrt_pos.mpr (lt_of_le_of_ne hdξ (Ne.symm hz))
  have hle : Real.sqrt (d ξ) ≤ ∫ x, w x * Real.sqrt (d x) := by
    apply (mul_le_mul_iff_right₀ hsξ).mp
    rw [Real.mul_self_sqrt hdξ]
    simpa only [mul_comm] using hmain
  have hsquare := mul_self_le_mul_self hsξ.le hle
  rw [Real.mul_self_sqrt hdξ] at hsquare
  simpa only [pow_two] using hsquare

lemma diagonal_le_scaled_integral {Λ : (Space → ℂ) → (Space → ℂ) → ℂ}
    (hΛ : IsTangentForm Λ)
    (harm : ∀ φ h, IsTest φ → IsTest h → Λ (Δ φ) h = 0 ∧ Λ φ (Δ h) = 0)
    (θ : Mollifier) {ρ : ℝ} (hρ : 0 < ρ) (ξ : Space) :
    (tangentKernel θ Λ ξ ξ).re ≤
      ∫ x, θ.scaled ρ (x - ξ) * (tangentKernel θ Λ x x).re := by
  let d := fun x => (tangentKernel θ Λ x x).re
  let w := fun x => θ.scaled ρ (x - ξ)
  have hwc : Continuous w := (θ.scale hρ).smooth.continuous.comp
    (continuous_id.sub continuous_const)
  have hwcompact : HasCompactSupport w :=
    (θ.scale hρ).compact.comp_homeomorph (Homeomorph.addRight (-ξ))
  have hdc : Continuous d := tangentKernel_diagonal_continuous hΛ θ
  have hsqc : Continuous (fun x => Real.sqrt (d x)) := Real.continuous_sqrt.comp hdc
  have hmass : ∫ x, w x = 1 := by
    have ht := integral_sub_right_eq_self (μ := volume) (θ.scaled ρ) ξ
    simpa only [w] using ht.trans (θ.scale hρ).mass
  have hw : Integrable w := hwc.integrable_of_hasCompactSupport hwcompact
  have hwf : Integrable (fun x => w x * Real.sqrt (d x)) :=
    (hwc.mul hsqc).integrable_of_hasCompactSupport hwcompact.mul_right
  have hwf2 : Integrable (fun x => w x * (Real.sqrt (d x)) ^ 2) :=
    (hwc.mul (hsqc.pow 2)).integrable_of_hasCompactSupport hwcompact.mul_right
  have hj := weighted_sq_integral_le hwc.measurable hsqc.measurable hw hwf hwf2
    (fun x => (θ.scale hρ).nonneg _) hmass
  have heq : (∫ x, w x * (Real.sqrt (d x)) ^ 2) = ∫ x, w x * d x := by
    apply integral_congr_ae
    filter_upwards with x
    rw [Real.sq_sqrt (tangentKernel_diag_nonneg hΛ θ x)]
  rw [heq] at hj
  change d ξ ≤ ∫ x, w x * d x
  exact (diagonal_le_integral_sqrt_sq hΛ harm θ hρ ξ).trans hj

lemma diagonal_growth_large {ℓ : ℝ} {Λ : (Space → ℂ) → (Space → ℂ) → ℂ}
    (hΛ : IsTangentForm Λ)
    (harm : ∀ φ h, IsTest φ → IsTest h → Λ (Δ φ) h = 0 ∧ Λ φ (Δ h) = 0)
    (θ : Mollifier)
    (hg : ∀ b > 0, (∫ ξ, Real.exp (-‖ξ‖ ^ 2 / (2 * b ^ 2)) *
      (tangentKernel θ Λ ξ ξ).re) = b ^ (3 + 2 * ℓ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : Space, ∀ ρ : ℝ, 1 ≤ ρ → ‖ξ‖ ≤ ρ →
      (tangentKernel θ Λ ξ ξ).re ≤ C * ρ ^ (2 * ℓ) := by
  obtain ⟨S₀, hS₀⟩ := θ.compact.isCompact.isBounded.subset_closedBall (0 : Space)
  obtain ⟨M, hM⟩ := θ.smooth.continuous.bounded_above_of_compact_support θ.compact
  let S := max S₀ 0 + 1
  have hS : 0 < S := by dsimp [S]; linarith [le_max_right S₀ 0]
  have hM0 : 0 ≤ M := (norm_nonneg (θ.profile 0)).trans (hM 0)
  let C := M * Real.exp (1 / 2 : ℝ) * S ^ (3 + 2 * ℓ)
  refine ⟨C, by positivity, fun ξ ρ hρ1 hξρ => ?_⟩
  have hρ : 0 < ρ := zero_lt_one.trans_le hρ1
  let B := Metric.closedBall (0 : Space) (S * ρ)
  let A := (ρ⁻¹) ^ 3 * M
  have hA : 0 ≤ A := by positivity
  have hprofile (x : Space) : θ.profile x ≤ M := by
    have := hM x
    rw [Real.norm_of_nonneg (θ.nonneg x)] at this
    exact this
  have hsupport (x : Space) (hx : θ.scaled ρ (x - ξ) ≠ 0) : x ∈ B := by
    have hp : θ.profile (ρ⁻¹ • (x - ξ)) ≠ 0 := by
      intro hz
      apply hx
      simp [Mollifier.scaled, hz]
    have hp' : ρ⁻¹ • (x - ξ) ∈ tsupport θ.profile := subset_closure hp
    have hn := hS₀ hp'
    have hn' : ‖ρ⁻¹ • (x - ξ)‖ ≤ S₀ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hn
    have hs0 : S₀ ≤ S := by dsimp [S]; linarith [le_max_left S₀ 0]
    have hnorm : ‖x‖ ≤ S * ρ := by
      have htri := norm_add_le (x - ξ) ξ
      have hsub : ‖x - ξ‖ ≤ ρ * S₀ := by
        calc
          ‖x - ξ‖ = ρ * ‖ρ⁻¹ • (x - ξ)‖ := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le)]
            field_simp [hρ.ne']
          _ ≤ ρ * S₀ := mul_le_mul_of_nonneg_left hn' hρ.le
      have hS0 : S₀ + 1 ≤ S := by dsimp [S]; linarith [le_max_left S₀ 0]
      calc
        ‖x‖ ≤ ‖x - ξ‖ + ‖ξ‖ := by simpa using htri
        _ ≤ ρ * S₀ + ρ := add_le_add hsub hξρ
        _ ≤ ρ * S := by nlinarith [hρ.le, hξρ]
        _ = S * ρ := mul_comm _ _
    simpa [B, Metric.mem_closedBall, dist_zero_right] using hnorm
  have hpoint (x : Space) : θ.scaled ρ (x - ξ) * (tangentKernel θ Λ x x).re ≤
      A * B.indicator (fun y => (tangentKernel θ Λ y y).re) x := by
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
      apply mul_le_mul_of_nonneg_right _ (tangentKernel_diag_nonneg hΛ θ x)
      exact mul_le_mul_of_nonneg_left (hprofile _) (by positivity)
    · rw [indicator_of_notMem hx]
      have hz : θ.scaled ρ (x - ξ) = 0 := by
        by_contra hn
        exact hx (hsupport x hn)
      simp [hz]
  have hleft : Integrable (fun x => θ.scaled ρ (x - ξ) * (tangentKernel θ Λ x x).re) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (((θ.scale hρ).smooth.continuous.comp (continuous_id.sub continuous_const)).mul
        (tangentKernel_diagonal_continuous hΛ θ))
    · exact (θ.scale hρ).compact.comp_homeomorph (Homeomorph.addRight (-ξ)) |>.mul_right
  have hright : Integrable (fun x => A * B.indicator (fun y => (tangentKernel θ Λ y y).re) x) := by
    apply Integrable.const_mul
    exact (tangentKernel_diagonal_continuous hΛ θ).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _) |>.integrable_indicator measurableSet_closedBall
  calc
    _ ≤ ∫ x, θ.scaled ρ (x - ξ) * (tangentKernel θ Λ x x).re :=
      diagonal_le_scaled_integral hΛ harm θ hρ ξ
    _ ≤ ∫ x, A * B.indicator (fun y => (tangentKernel θ Λ y y).re) x := by
      apply integral_mono_ae hleft hright
      filter_upwards with x
      exact hpoint x
    _ = A * ∫ x in B, (tangentKernel θ Λ x x).re := by
      rw [integral_const_mul, integral_indicator measurableSet_closedBall]
    _ ≤ A * (Real.exp (1 / 2 : ℝ) * (S * ρ) ^ (3 + 2 * ℓ)) := by
      gcongr
      exact gaussian_ball_bound_of_continuous (tangentKernel_diag_nonneg hΛ θ)
        (tangentKernel_diagonal_continuous hΛ θ) hg (mul_pos hS hρ)
    _ = C * ρ ^ (2 * ℓ) := by
      have hinv : (ρ⁻¹) ^ 3 = (ρ ^ (3 : ℝ))⁻¹ := by
        rw [← Real.rpow_natCast, Real.inv_rpow hρ.le]
        norm_num
      have hpow : A * (Real.exp (1 / 2 : ℝ) * (S * ρ) ^ (3 + 2 * ℓ)) =
          M * Real.exp (1 / 2 : ℝ) * S ^ (3 + 2 * ℓ) * ρ ^ (2 * ℓ) := by
        dsimp [A]
        rw [Real.mul_rpow hS.le hρ.le, Real.rpow_add hρ 3 (2 * ℓ), hinv]
        field_simp [Real.rpow_pos_of_pos hρ (3 : ℝ) |>.ne']
      simpa only [C] using hpow

lemma ell_nonneg {ℓ : ℝ} {Λ : (Space → ℂ) → (Space → ℂ) → ℂ} (hΛ : IsTangentForm Λ)
    (harm : ∀ φ h, IsTest φ → IsTest h → Λ (Δ φ) h = 0 ∧ Λ φ (Δ h) = 0)
    (θ : Mollifier)
    (hg : ∀ b > 0, (∫ ξ, Real.exp (-‖ξ‖ ^ 2 / (2 * b ^ 2)) *
      (tangentKernel θ Λ ξ ξ).re) = b ^ (3 + 2 * ℓ)) : 0 ≤ ℓ := by
  obtain ⟨C, hC, hgrow⟩ := diagonal_growth_large hΛ harm θ hg
  by_contra hn
  have hl : ℓ < 0 := lt_of_not_ge hn
  have hzero (ξ : Space) : (tangentKernel θ Λ ξ ξ).re = 0 := by
    let R : ℕ → ℝ := fun n => (n : ℝ)
    have hp : Tendsto (fun r : ℝ => r ^ (2 * ℓ)) atTop (𝓝 0) := by
      have hp := tendsto_rpow_neg_atTop (show 0 < -2 * ℓ by linarith)
      simpa only [show -2 * ℓ = -(2 * ℓ) by ring, neg_neg] using hp
    have hlim : Tendsto (fun n => C * R n ^ (2 * ℓ)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (hp.comp tendsto_natCast_atTop_atTop)
    obtain ⟨N, hN⟩ := exists_nat_ge (max 1 ‖ξ‖)
    have hle : ∀ᶠ n in atTop, (tangentKernel θ Λ ξ ξ).re ≤ C * R n ^ (2 * ℓ) := by
      filter_upwards [eventually_ge_atTop N] with n hn
      apply hgrow ξ (R n)
      · exact (le_trans (le_max_left _ _) hN).trans (by
          dsimp [R]
          exact_mod_cast hn)
      · exact (le_trans (le_max_right _ _) hN).trans (by
          dsimp [R]
          exact_mod_cast hn)
    have hz : (tangentKernel θ Λ ξ ξ).re ≤ 0 := by
      by_contra hn
      have hp : 0 < (tangentKernel θ Λ ξ ξ).re := lt_of_not_ge hn
      obtain ⟨n, hn, hle'⟩ := ((hlim.eventually (eventually_lt_nhds hp)).and hle).exists
      exact (not_lt_of_ge hle') hn
    exact le_antisymm hz (tangentKernel_diag_nonneg hΛ θ ξ)
  have hone := hg 1 zero_lt_one
  have hz : (∫ ξ, Real.exp (-‖ξ‖ ^ 2 / 2) * (tangentKernel θ Λ ξ ξ).re) = 0 := by
    calc
      _ = ∫ _ : Space, (0 : ℝ) := by
        apply integral_congr_ae
        filter_upwards with ξ
        rw [hzero]
        simp
      _ = 0 := by simp
  norm_num at hone
  rw [hz] at hone
  norm_num at hone

lemma diagonal_growth_global {ℓ : ℝ} {Λ : (Space → ℂ) → (Space → ℂ) → ℂ}
    (hΛ : IsTangentForm Λ)
    (harm : ∀ φ h, IsTest φ → IsTest h → Λ (Δ φ) h = 0 ∧ Λ φ (Δ h) = 0)
    (θ : Mollifier)
    (hg : ∀ b > 0, (∫ ξ, Real.exp (-‖ξ‖ ^ 2 / (2 * b ^ 2)) *
      (tangentKernel θ Λ ξ ξ).re) = b ^ (3 + 2 * ℓ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, (tangentKernel θ Λ x x).re ≤
      C * (1 + ‖x‖) ^ (2 * ℓ) := by
  obtain ⟨C, hC, hgrow⟩ := diagonal_growth_large hΛ harm θ hg
  have hl : 0 ≤ ℓ := ell_nonneg hΛ harm θ hg
  refine ⟨C, hC, fun x => ?_⟩
  by_cases hx : 1 ≤ ‖x‖
  · calc
      _ ≤ C * ‖x‖ ^ (2 * ℓ) := hgrow x ‖x‖ hx (le_refl _)
      _ ≤ C * (1 + ‖x‖) ^ (2 * ℓ) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)) hC
  · have hx' : ‖x‖ ≤ 1 := (lt_of_not_ge hx).le
    calc
      _ ≤ C * (1 : ℝ) ^ (2 * ℓ) := hgrow x 1 le_rfl hx'
      _ ≤ C * (1 + ‖x‖) ^ (2 * ℓ) := by
        have h1 : (1 : ℝ) ^ (2 * ℓ) ≤ (1 + ‖x‖) ^ (2 * ℓ) :=
          Real.rpow_le_rpow zero_le_one (by linarith [norm_nonneg x]) (by linarith)
        rw [Real.one_rpow] at h1 ⊢
        exact mul_le_mul_of_nonneg_left h1 hC

lemma tangentKernel_growth_natural {ℓ : ℝ} {Λ : (Space → ℂ) → (Space → ℂ) → ℂ}
    (hΛ : IsTangentForm Λ)
    (harm : ∀ φ h, IsTest φ → IsTest h → Λ (Δ φ) h = 0 ∧ Λ φ (Δ h) = 0)
    (θ : Mollifier)
    (hg : ∀ b > 0, (∫ ξ, Real.exp (-‖ξ‖ ^ 2 / (2 * b ^ 2)) *
      (tangentKernel θ Λ ξ ξ).re) = b ^ (3 + 2 * ℓ)) :
    ∃ N : ℕ, ∀ ζ : Space, ∃ C : ℝ, ∀ ξ,
      ‖tangentKernel θ Λ ξ ζ‖ ≤ C * (1 + ‖ξ‖) ^ N := by
  obtain ⟨C, hC, hd⟩ := diagonal_growth_global hΛ harm θ hg
  have hl : 0 ≤ ℓ := ell_nonneg hΛ harm θ hg
  let N := Nat.ceil ℓ
  refine ⟨N, fun ζ => ?_⟩
  refine ⟨Real.sqrt C * Real.sqrt ((tangentKernel θ Λ ζ ζ).re), fun ξ => ?_⟩
  have hb := (tangentKernel_norm_sq_le_diagonal hΛ θ ξ ζ).trans
    (mul_le_mul_of_nonneg_right (hd ξ) (tangentKernel_diag_nonneg hΛ θ ζ))
  have hbase : 1 ≤ 1 + ‖ξ‖ := by linarith [norm_nonneg ξ]
  have hCN : (1 + ‖ξ‖) ^ (2 * ℓ) ≤ (1 + ‖ξ‖) ^ (2 * N : ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_le hbase
    have : ℓ ≤ (N : ℝ) := Nat.le_ceil ℓ
    dsimp [N]
    nlinarith
  have hb' : ‖tangentKernel θ Λ ξ ζ‖ ^ 2 ≤
      (Real.sqrt C * Real.sqrt ((tangentKernel θ Λ ζ ζ).re) * (1 + ‖ξ‖) ^ N) ^ 2 := by
    calc
      _ ≤ C * (1 + ‖ξ‖) ^ (2 * ℓ) * (tangentKernel θ Λ ζ ζ).re := hb
      _ ≤ C * (1 + ‖ξ‖) ^ (2 * N : ℝ) * (tangentKernel θ Λ ζ ζ).re :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCN hC)
          (tangentKernel_diag_nonneg hΛ θ ζ)
      _ = _ := by
        rw [show (2 * (N : ℝ)) = ((2 * N : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [show 2 * N = N * 2 by omega, pow_mul]
        simp only [mul_pow, Real.sq_sqrt (tangentKernel_diag_nonneg hΛ θ ζ),
          Real.sq_sqrt hC]
        ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hb'

lemma exists_polynomial_section {ℓ : ℝ} {Λ : (Space → ℂ) → (Space → ℂ) → ℂ}
    (hΛ : IsTangentForm Λ)
    (harm : ∀ φ h, IsTest φ → IsTest h → Λ (Δ φ) h = 0 ∧ Λ φ (Δ h) = 0)
    (θ : Mollifier)
    (hg : ∀ b > 0, (∫ ξ, Real.exp (-‖ξ‖ ^ 2 / (2 * b ^ 2)) *
      (tangentKernel θ Λ ξ ξ).re) = b ^ (3 + 2 * ℓ)) :
    ∃ N : ℕ, ∀ ζ : Space, ∃ P : MvPolynomial (Fin 3) ℂ,
      P.totalDegree ≤ N ∧ ∀ ξ,
        tangentKernel θ Λ ξ ζ = MvPolynomial.eval (fun i => ((ξ i : ℝ) : ℂ)) P := by
  obtain ⟨N, hgrow⟩ := tangentKernel_growth_natural hΛ harm θ hg
  refine ⟨N, fun ζ => ?_⟩
  obtain ⟨C, hC⟩ := hgrow ζ
  exact ⟨complexTaylorPolynomial (fun ξ => tangentKernel θ Λ ξ ζ) N,
    complexTaylorPolynomial_totalDegree _ _, fun ξ =>
      eval_complexTaylorPolynomial (tangentKernel_harmonic_left hΛ harm θ ζ) hC ξ⟩

def reCoefficientPolynomial {σ : Type*} [DecidableEq σ] (p : MvPolynomial σ ℂ) :
    MvPolynomial σ ℝ :=
  ∑ d ∈ p.support, MvPolynomial.monomial d (p.coeff d).re

def imCoefficientPolynomial {σ : Type*} [DecidableEq σ] (p : MvPolynomial σ ℂ) :
    MvPolynomial σ ℝ :=
  ∑ d ∈ p.support, MvPolynomial.monomial d (p.coeff d).im

lemma eval_reCoefficientPolynomial {σ : Type*} [DecidableEq σ]
    (p : MvPolynomial σ ℂ) (x : σ → ℝ) :
    MvPolynomial.eval x (reCoefficientPolynomial p) =
      (MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) p).re := by
  simp only [reCoefficientPolynomial, map_sum, MvPolynomial.eval_monomial]
  rw [MvPolynomial.eval_eq]
  change _ = Complex.reCLM (∑ d ∈ p.support, p.coeff d * ∏ i ∈ d.support, (x i : ℂ) ^ d i)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hprod : (∏ i ∈ d.support, (x i : ℂ) ^ d i) =
      ((∏ i ∈ d.support, x i ^ d i : ℝ) : ℂ) := by
    norm_cast
  rw [hprod]
  change _ = (p.coeff d * ((∏ i ∈ d.support, x i ^ d i : ℝ) : ℂ)).re
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    zero_mul, mul_zero, sub_zero, add_zero]
  rfl

lemma eval_imCoefficientPolynomial {σ : Type*} [DecidableEq σ]
    (p : MvPolynomial σ ℂ) (x : σ → ℝ) :
    MvPolynomial.eval x (imCoefficientPolynomial p) =
      (MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) p).im := by
  simp only [imCoefficientPolynomial, map_sum, MvPolynomial.eval_monomial]
  rw [MvPolynomial.eval_eq]
  change _ = Complex.imCLM (∑ d ∈ p.support, p.coeff d * ∏ i ∈ d.support, (x i : ℂ) ^ d i)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hprod : (∏ i ∈ d.support, (x i : ℂ) ^ d i) =
      ((∏ i ∈ d.support, x i ^ d i : ℝ) : ℂ) := by
    norm_cast
  rw [hprod]
  change _ = (p.coeff d * ((∏ i ∈ d.support, x i ^ d i : ℝ) : ℂ)).im
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    zero_mul, mul_zero, sub_zero, add_zero]
  rw [zero_add]
  rfl

lemma complex_polynomial_eq_zero_of_eval_real {σ : Type*} [DecidableEq σ]
    (p : MvPolynomial σ ℂ)
    (hp : ∀ x : σ → ℝ, MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) p = 0) : p = 0 := by
  have hre : reCoefficientPolynomial p = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [eval_reCoefficientPolynomial, hp]
    rfl
  have him : imCoefficientPolynomial p = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [eval_imCoefficientPolynomial, hp]
    rfl
  ext d
  apply Complex.ext
  · by_cases hd : d ∈ p.support
    · have h := congrArg (fun q : MvPolynomial σ ℝ => q.coeff d) hre
      simpa [reCoefficientPolynomial, hd] using h
    · have hz : p.coeff d = 0 := by simpa using hd
      simp [hz]
  · by_cases hd : d ∈ p.support
    · have h := congrArg (fun q : MvPolynomial σ ℝ => q.coeff d) him
      simpa [imCoefficientPolynomial, hd] using h
    · have hz : p.coeff d = 0 := by simpa using hd
      simp [hz]

lemma interpolate_coefficient {N : ℕ} {Λ : (Space → ℂ) → (Space → ℂ) → ℂ}
    (hΛ : IsTangentForm Λ)
    (P : Space → MvPolynomial (Fin 3) ℂ)
    (hPdeg : ∀ ζ, (P ζ).totalDegree ≤ N)
    (hP : ∀ ξ ζ, tangentKernel θ Λ ξ ζ =
      MvPolynomial.eval (fun i => ((ξ i : ℝ) : ℂ)) (P ζ)) (d : Fin 3 →₀ ℕ) :
    ∃ A : MvPolynomial (Fin 3) ℂ, ∀ ζ,
      (P ζ).coeff d = MvPolynomial.eval (fun i => ((ζ i : ℝ) : ℂ)) A := by
  let V := MvPolynomial.restrictTotalDegree (Fin 3) ℂ N
  let E : Space → V →ₗ[ℂ] ℂ := fun x =>
    { toFun := fun p => MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) p.1
      map_add' := by intro a b; simp
      map_smul' := by intro c a; simp }
  let K : V →ₗ[ℂ] ℂ := (MvPolynomial.lcoeff ℂ d).comp V.subtype
  have hker : (⨅ x, LinearMap.ker (E x)) ≤ LinearMap.ker K := by
    intro p hp
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hp ⊢
    have hz : (p : MvPolynomial (Fin 3) ℂ) = 0 := by
      apply complex_polynomial_eq_zero_of_eval_real
      intro x
      exact hp (WithLp.toLp 2 x)
    have hp0 : p = 0 := Subtype.ext hz
    rw [hp0]
    simp
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (FiniteDimensional.mem_span_of_iInf_ker_le_ker hker)
  let Q : Space → MvPolynomial (Fin 3) ℂ := fun x => (P x).map (starRingEnd ℂ)
  refine ⟨c.sum fun x a => a • Q x, fun ζ => ?_⟩
  have hEval (x : Space) :
      MvPolynomial.eval (fun i => ((ζ i : ℝ) : ℂ)) (Q x) =
        MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) (P ζ) := by
    have hconj : MvPolynomial.eval₂ (starRingEnd ℂ) (fun i => ((ζ i : ℝ) : ℂ)) (P x) =
        starRingEnd ℂ (MvPolynomial.eval (fun i => ((ζ i : ℝ) : ℂ)) (P x)) := by
      simp [MvPolynomial.eval₂_eq, MvPolynomial.eval, map_sum, map_mul, map_prod, map_pow,
        Complex.conj_ofReal]
    simp only [Q, MvPolynomial.eval_map]
    rw [hconj, ← hP ζ x, ← hP x ζ]
    exact (tangentKernel_herm hΛ θ ζ x).symm
  symm
  change MvPolynomial.eval (fun i => ((ζ i : ℝ) : ℂ))
      (c.sum fun x a => a • Q x) = (P ζ).coeff d
  simp only [Finsupp.sum, map_sum, map_smul]
  calc
    _ = ∑ x ∈ c.support, c x • E x
        ⟨P ζ, MvPolynomial.mem_restrictTotalDegree _ _ _ |>.mpr (hPdeg ζ)⟩ := by
      apply Finset.sum_congr rfl
      intro x _
      rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
      exact congrArg (fun z : ℂ => c x • z) (hEval x)
    _ = K ⟨P ζ, MvPolynomial.mem_restrictTotalDegree _ _ _ |>.mpr (hPdeg ζ)⟩ := by
      have hc' := congrArg (fun L : V →ₗ[ℂ] ℂ =>
        L ⟨P ζ, MvPolynomial.mem_restrictTotalDegree _ _ _ |>.mpr (hPdeg ζ)⟩) hc
      simpa only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply] using hc'
    _ = _ := rfl

lemma exists_diagonal_polynomial {N : ℕ} {Λ : (Space → ℂ) → (Space → ℂ) → ℂ}
    (hΛ : IsTangentForm Λ) (P : Space → MvPolynomial (Fin 3) ℂ)
    (hPdeg : ∀ ζ, (P ζ).totalDegree ≤ N)
    (hP : ∀ ξ ζ, tangentKernel θ Λ ξ ζ =
      MvPolynomial.eval (fun i => ((ξ i : ℝ) : ℂ)) (P ζ)) :
    ∃ D : MvPolynomial (Fin 3) ℂ, ∀ ξ,
      tangentKernel θ Λ ξ ξ = MvPolynomial.eval (fun i => ((ξ i : ℝ) : ℂ)) D := by
  let S : Set (Fin 3 →₀ ℕ) := {d | Finsupp.weight (fun _ => 1) d ≤ N}
  have hfin : S.Finite := by
    dsimp [S]
    exact Finsupp.finite_of_nat_weight_le (fun _ => 1) (by simp) N
  let M := hfin.toFinset
  have hmem (d : Fin 3 →₀ ℕ) : d ∈ M ↔ Finsupp.weight (fun _ => 1) d ≤ N := by
    simp [M, S]
  choose A hA using fun d => interpolate_coefficient hΛ P hPdeg hP d
  let D := ∑ d ∈ M, A d * MvPolynomial.monomial d 1
  refine ⟨D, fun ξ => ?_⟩
  rw [hP ξ ξ]
  conv_lhs => rw [MvPolynomial.as_sum (P ξ)]
  simp only [D, map_sum, map_mul, MvPolynomial.eval_monomial, mul_one, one_mul]
  simp_rw [← hA]
  apply Finset.sum_subset
  · intro d hd
    apply (hmem d).mpr
    have hd' := hPdeg ξ
    rw [MvPolynomial.totalDegree] at hd'
    rw [Finsupp.weight_apply]
    simp only [Pi.one_apply, smul_eq_mul, mul_one]
    exact (Finset.le_sup (f := fun d : Fin 3 →₀ ℕ => ∑ i ∈ d.support, d i) hd).trans hd'
  · intro d hdM hd
    simp [MvPolynomial.notMem_support_iff.mp hd]

end ThermalCrystals.Ground.HarmonicTangent
