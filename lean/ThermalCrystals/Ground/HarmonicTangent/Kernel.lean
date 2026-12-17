import ThermalCrystals.Ground.HarmonicTangent.TranslationRegularity

noncomputable section
namespace ThermalCrystals.Ground.HarmonicTangent

open MeasureTheory Filter Topology Set
open scoped Laplacian ContDiff Convolution InnerProductSpace ENNReal Topology

def Mollifier.test (θ : Mollifier) (ξ : Space) : Space → ℂ := fun x => (θ.profile (x - ξ) : ℂ)

lemma Mollifier.test_isTest (θ : Mollifier) (ξ : Space) : IsTest (θ.test ξ) := by
  have hbase : IsTest (fun x => (θ.profile x : ℂ)) := by
    refine ⟨Complex.ofRealCLM.contDiff.comp θ.smooth, ?_⟩
    change HasCompactSupport (Complex.ofRealCLM ∘ θ.profile)
    exact θ.compact.comp_left rfl
  exact testTranslate_isTest hbase ξ

lemma testTranslate_support_of_norm {φ : Space → ℂ} {R S : ℝ}
    (hR : tsupport φ ⊆ Metric.closedBall 0 R) {a : Space} (ha : ‖a‖ ≤ S) :
    tsupport (testTranslate φ a) ⊆ Metric.closedBall 0 (R + S) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  have hφa : x - a ∈ tsupport φ := by
    by_contra hn
    apply hx
    change φ (x - a) = 0
    exact image_eq_zero_of_notMem_tsupport hn
  have hnorm : ‖x - a‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hφa
  have htri := norm_add_le (x - a) a
  have hnormx : ‖x‖ ≤ R + S := by
    calc
      ‖x‖ = ‖(x - a) + a‖ := by simp
      _ ≤ ‖x - a‖ + ‖a‖ := norm_add_le _ _
      _ ≤ R + S := add_le_add hnorm ha
  simpa [Metric.mem_closedBall, dist_zero_right] using hnormx

lemma tangentKernel_continuous {Λ : (Space → ℂ) → (Space → ℂ) → ℂ} (hΛ : IsTangentForm Λ)
    (θ : Mollifier) : Continuous (fun p : Space × Space => tangentKernel θ Λ p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨ξ₀, ζ₀⟩
  let ψ := θ.test 0
  have hψ : IsTest ψ := θ.test_isTest 0
  have htest (a : Space) : θ.test a = testTranslate ψ a := by
    funext x
    simp [ψ, Mollifier.test, testTranslate]
  obtain ⟨R₀, hR₀⟩ := hψ.2.isCompact.isBounded.subset_closedBall (0 : Space)
  let R := max R₀ 0 + (max ‖ξ₀‖ ‖ζ₀‖ + 1)
  have hRmax : tsupport ψ ⊆ Metric.closedBall 0 (max R₀ 0) :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨C, hC⟩ := hΛ.bound R
  let K := max C 0
  have hK : 0 ≤ K := le_max_right _ _
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hε' : 0 < ε / (4 * (K + 1) * ((eLpNorm ψ 2 volume).toReal + 1)) := by positivity
  have htξ := testTranslate_tendsto hψ ξ₀
  have htζ := testTranslate_tendsto hψ ζ₀
  have hevξ := (Metric.tendsto_nhds.mp htξ) _ hε'
  have hevζ := (Metric.tendsto_nhds.mp htζ) _ hε'
  have hnear : Metric.ball (ξ₀, ζ₀) 1 ∈ 𝓝 (ξ₀, ζ₀) := Metric.ball_mem_nhds _ zero_lt_one
  have hevξ' := (continuous_fst.tendsto (ξ₀, ζ₀)).eventually hevξ
  have hevζ' := (continuous_snd.tendsto (ξ₀, ζ₀)).eventually hevζ
  filter_upwards [hevξ', hevζ', hnear] with p hξ hζ hp
  have hpξ : ‖p.1‖ ≤ ‖ξ₀‖ + 1 := by
    have hp' : dist p (ξ₀, ζ₀) < 1 := by simpa using hp
    have hdist : dist p.1 ξ₀ < 1 := (le_max_left _ _).trans_lt (by simpa [Prod.dist_eq] using hp')
    calc ‖p.1‖ = ‖(p.1 - ξ₀) + ξ₀‖ := by simp
      _ ≤ ‖p.1 - ξ₀‖ + ‖ξ₀‖ := norm_add_le _ _
      _ ≤ ‖ξ₀‖ + 1 := by rw [dist_eq_norm] at hdist; linarith
  have hpζ : ‖p.2‖ ≤ ‖ζ₀‖ + 1 := by
    have hp' : dist p (ξ₀, ζ₀) < 1 := by simpa using hp
    have hdist : dist p.2 ζ₀ < 1 := (le_max_right _ _).trans_lt (by simpa [Prod.dist_eq] using hp')
    calc ‖p.2‖ = ‖(p.2 - ζ₀) + ζ₀‖ := by simp
      _ ≤ ‖p.2 - ζ₀‖ + ‖ζ₀‖ := norm_add_le _ _
      _ ≤ ‖ζ₀‖ + 1 := by rw [dist_eq_norm] at hdist; linarith
  have hsξ : tsupport (θ.test p.1) ⊆ Metric.closedBall 0 R := by
    rw [htest]
    simpa [R] using testTranslate_support_of_norm hRmax
      (S := max ‖ξ₀‖ ‖ζ₀‖ + 1)
      (hpξ.trans (by gcongr; exact le_max_left ‖ξ₀‖ ‖ζ₀‖))
  have hsζ : tsupport (θ.test p.2) ⊆ Metric.closedBall 0 R := by
    rw [htest]
    simpa [R] using testTranslate_support_of_norm hRmax
      (S := max ‖ξ₀‖ ‖ζ₀‖ + 1)
      (hpζ.trans (by gcongr; exact le_max_right ‖ξ₀‖ ‖ζ₀‖))
  have hsξ₀ : tsupport (θ.test ξ₀) ⊆ Metric.closedBall 0 R := by
    rw [htest]
    simpa [R] using testTranslate_support_of_norm hRmax
      (S := max ‖ξ₀‖ ‖ζ₀‖ + 1)
      (show ‖ξ₀‖ ≤ max ‖ξ₀‖ ‖ζ₀‖ + 1 by linarith [le_max_left ‖ξ₀‖ ‖ζ₀‖])
  have hsζ₀ : tsupport (θ.test ζ₀) ⊆ Metric.closedBall 0 R := by
    rw [htest]
    simpa [R] using testTranslate_support_of_norm hRmax
      (S := max ‖ξ₀‖ ‖ζ₀‖ + 1)
      (show ‖ζ₀‖ ≤ max ‖ξ₀‖ ‖ζ₀‖ + 1 by linarith [le_max_right ‖ξ₀‖ ‖ζ₀‖])
  have hident : tangentKernel θ Λ p.1 p.2 - tangentKernel θ Λ ξ₀ ζ₀ =
      Λ (θ.test p.1 - θ.test ξ₀) (θ.test p.2) +
      Λ (θ.test ξ₀) (θ.test p.2 - θ.test ζ₀) := by
    dsimp [tangentKernel]
    change Λ (θ.test p.1) (θ.test p.2) - Λ (θ.test ξ₀) (θ.test ζ₀) = _
    rw [hΛ.sub_left _ _ _ (θ.test_isTest p.1) (θ.test_isTest ξ₀) (θ.test_isTest p.2),
      hΛ.sub_right _ _ _ (θ.test_isTest ξ₀) (θ.test_isTest p.2) (θ.test_isTest ζ₀)]
    ring
  rw [dist_eq_norm, hident]
  have hb₁ := hC _ _ ((θ.test_isTest p.1).sub (θ.test_isTest ξ₀)) (θ.test_isTest p.2)
    ((tsupport_sub _ _).trans (union_subset hsξ hsξ₀)) hsζ
  have hb₂ := hC _ _ (θ.test_isTest ξ₀) ((θ.test_isTest p.2).sub (θ.test_isTest ζ₀))
    hsξ₀ ((tsupport_sub _ _).trans (union_subset hsζ hsζ₀))
  have hb₁' : ‖Λ (θ.test p.1 - θ.test ξ₀) (θ.test p.2)‖ ≤
      K * (eLpNorm (θ.test p.1 - θ.test ξ₀) 2 volume).toReal * (eLpNorm (θ.test p.2) 2 volume).toReal :=
    hb₁.trans (by gcongr; exact le_max_left _ _)
  have hb₂' : ‖Λ (θ.test ξ₀) (θ.test p.2 - θ.test ζ₀)‖ ≤
      K * (eLpNorm (θ.test ξ₀) 2 volume).toReal * (eLpNorm (θ.test p.2 - θ.test ζ₀) 2 volume).toReal :=
    hb₂.trans (by gcongr; exact le_max_left _ _)
  have hξ' : (eLpNorm (θ.test p.1 - θ.test ξ₀) 2 volume).toReal <
      ε / (4 * (K + 1) * ((eLpNorm ψ 2 volume).toReal + 1)) := by
    have h := hξ
    simp only [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at h
    simpa only [htest] using h
  have hζ' : (eLpNorm (θ.test p.2 - θ.test ζ₀) 2 volume).toReal <
      ε / (4 * (K + 1) * ((eLpNorm ψ 2 volume).toReal + 1)) := by
    have h := hζ
    simp only [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at h
    simpa only [htest] using h
  have hnorm (a : Space) : eLpNorm (θ.test a) 2 volume = eLpNorm ψ 2 volume := by
    rw [htest]
    exact eLpNorm_testTranslate hψ a
  have hb₁'' : ‖Λ (θ.test p.1 - θ.test ξ₀) (θ.test p.2)‖ ≤
      K * (eLpNorm (θ.test p.1 - θ.test ξ₀) 2 volume).toReal * (eLpNorm ψ 2 volume).toReal := by
    simpa only [hnorm] using hb₁'
  have hb₂'' : ‖Λ (θ.test ξ₀) (θ.test p.2 - θ.test ζ₀)‖ ≤
      K * (eLpNorm ψ 2 volume).toReal * (eLpNorm (θ.test p.2 - θ.test ζ₀) 2 volume).toReal := by
    rw [← hnorm ξ₀]
    exact hb₂'
  let Q := 4 * (K + 1) * ((eLpNorm ψ 2 volume).toReal + 1)
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hεQ : K * (ε / Q) * (eLpNorm ψ 2 volume).toReal ≤ ε / 4 := by
    rw [show K * (ε / Q) * (eLpNorm ψ 2 volume).toReal =
      (K * (eLpNorm ψ 2 volume).toReal * ε) / Q by ring]
    apply (div_le_iff₀ hQ).2
    dsimp [Q]
    nlinarith [ENNReal.toReal_nonneg (a := eLpNorm ψ 2 volume)]
  have hεQ' : K * (eLpNorm ψ 2 volume).toReal * (ε / Q) ≤ ε / 4 := by
    calc
      K * (eLpNorm ψ 2 volume).toReal * (ε / Q) =
          K * (ε / Q) * (eLpNorm ψ 2 volume).toReal := by ring
      _ ≤ ε / 4 := hεQ
  calc
    ‖Λ (θ.test p.1 - θ.test ξ₀) (θ.test p.2) +
        Λ (θ.test ξ₀) (θ.test p.2 - θ.test ζ₀)‖ ≤
        ‖Λ (θ.test p.1 - θ.test ξ₀) (θ.test p.2)‖ +
        ‖Λ (θ.test ξ₀) (θ.test p.2 - θ.test ζ₀)‖ := norm_add_le _ _
    _ ≤ K * (ε / Q) * (eLpNorm ψ 2 volume).toReal +
        K * (eLpNorm ψ 2 volume).toReal * (ε / Q) := by
      apply add_le_add
      · exact hb₁''.trans (by gcongr)
      · exact hb₂''.trans (by gcongr)
    _ ≤ ε / 4 + ε / 4 := add_le_add hεQ hεQ'
    _ < ε := by linarith

lemma tangentKernel_herm {Λ : (Space → ℂ) → (Space → ℂ) → ℂ} (hΛ : IsTangentForm Λ)
    (θ : Mollifier) (ξ ζ : Space) :
    tangentKernel θ Λ ζ ξ = starRingEnd ℂ (tangentKernel θ Λ ξ ζ) := by
  exact hΛ.herm (θ.test ξ) (θ.test ζ) (θ.test_isTest ξ) (θ.test_isTest ζ)

lemma tangentKernel_pos {Λ : (Space → ℂ) → (Space → ℂ) → ℂ} (hΛ : IsTangentForm Λ)
    (θ : Mollifier) (n : ℕ) (c : Fin n → ℂ) (ξ : Fin n → Space) :
    0 ≤ (∑ a, ∑ b, c a * starRingEnd ℂ (c b) * tangentKernel θ Λ (ξ a) (ξ b)).re ∧
      (∑ a, ∑ b, c a * starRingEnd ℂ (c b) * tangentKernel θ Λ (ξ a) (ξ b)).im = 0 := by
  classical
  let Φ : Space → ℂ := ∑ a, c a • θ.test (ξ a)
  have hΦ : IsTest Φ := IsTest.sum _ (fun a _ => (θ.test_isTest (ξ a)).smul (c a))
  have hexp : Λ Φ Φ = ∑ a, ∑ b, c a * starRingEnd ℂ (c b) *
      tangentKernel θ Λ (ξ a) (ξ b) := by
    rw [hΛ.sum_left]
    · apply Finset.sum_congr rfl
      intro a _
      rw [hΛ.smul_left (c a) (θ.test (ξ a)) Φ (θ.test_isTest (ξ a)) hΦ]
      rw [hΛ.sum_right Finset.univ (θ.test (ξ a)) (fun b => c b • θ.test (ξ b))
        (θ.test_isTest (ξ a)) (fun b _ => (θ.test_isTest (ξ b)).smul (c b))]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [hΛ.smul_right (c b) (θ.test (ξ a)) (θ.test (ξ b))
        (θ.test_isTest (ξ a)) (θ.test_isTest (ξ b))]
      change c a * (starRingEnd ℂ (c b) * Λ (θ.test (ξ a)) (θ.test (ξ b))) =
        c a * starRingEnd ℂ (c b) * Λ (θ.test (ξ a)) (θ.test (ξ b))
      ring
    · intro a _
      exact (θ.test_isTest (ξ a)).smul (c a)
    · exact hΦ
  rw [← hexp]
  exact ⟨(hΛ.pos Φ hΦ).2, (hΛ.pos Φ hΦ).1⟩

end ThermalCrystals.Ground.HarmonicTangent
