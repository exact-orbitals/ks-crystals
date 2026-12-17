import ThermalCrystals.Ground.HarmonicTangent.Diagonal

noncomputable section
namespace ThermalCrystals.Ground.HarmonicTangent

open MeasureTheory Filter Topology Set
open scoped Laplacian ContDiff Convolution InnerProductSpace ENNReal Topology

set_option maxHeartbeats 800000

lemma Mollifier.scaled_neg (θ : Mollifier) (δ : ℝ) (x : Space) :
    θ.scaled δ (-x) = θ.scaled δ x := by
  unfold Mollifier.scaled
  congr 1
  apply θ.radial
  simp

lemma Mollifier.scaled_sub_swap (θ : Mollifier) (δ : ℝ) (x ξ : Space) :
    θ.scaled δ (ξ - x) = θ.scaled δ (x - ξ) := by
  rw [show ξ - x = -(x - ξ) by abel, θ.scaled_neg]

lemma mollified_apply_eq_integral_test {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] [CompleteSpace H] (θ : Mollifier) {δ : ℝ} (hδ : 0 < δ)
    (F : Space → H) (ξ : Space) :
    (θ.scaled δ ⋆ F) ξ = ∫ x, (θ.scale hδ).test ξ x • F x := by
  rw [convolution_eq_swap]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Mollifier.test, Mollifier.scale, ContinuousLinearMap.lsmul_apply]
  rw [θ.scaled_sub_swap, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

lemma pairForm_mollified_self_re {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (θ : Mollifier) {δ : ℝ} (hδ : 0 < δ)
    (F : Space → H) (ξ : Space) :
    (pairForm F ((θ.scale hδ).test ξ) ((θ.scale hδ).test ξ)).re =
      ‖(θ.scaled δ ⋆ F) ξ‖ ^ 2 := by
  rw [pairForm, ← mollified_apply_eq_integral_test θ hδ F ξ]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

lemma tendsto_mollified_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {F : ℕ → Space → H} {ℓ : ℝ}
    {σ : ℕ → ℕ} {Λ : (Space → ℂ) → (Space → ℂ) → ℂ} (hΛ : IsTangentForm Λ)
    (lim : ∀ φ h, IsTest φ → IsTest h → Tendsto (fun k => pairForm (F (σ k)) φ h) atTop (𝓝 (Λ φ h)))
    (harm : ∀ φ h, IsTest φ → IsTest h → Λ (Δ φ) h = 0 ∧ Λ φ (Δ h) = 0)
    (θ : Mollifier) {δ : ℝ} (hδ : 0 < δ) (ξ : Space) :
    Tendsto (fun k => ‖(θ.scaled δ ⋆ F (σ k)) ξ‖ ^ 2) atTop
      (𝓝 (tangentKernel θ Λ ξ ξ).re) := by
  let κ := θ.scale hδ
  have hl := lim (κ.test ξ) (κ.test ξ) (κ.test_isTest ξ) (κ.test_isTest ξ)
  have hr := (Complex.reCLM.continuous.tendsto (Λ (κ.test ξ) (κ.test ξ))).comp hl
  change Tendsto (fun k => (pairForm (F (σ k)) (κ.test ξ) (κ.test ξ)).re) atTop
    (𝓝 (Λ (κ.test ξ) (κ.test ξ)).re) at hr
  change Tendsto (fun k => (pairForm (F (σ k)) (κ.test ξ) (κ.test ξ)).re) atTop
    (𝓝 (Λ (fun x => (θ.scaled δ (x - ξ) : ℂ)) (fun x => (θ.scaled δ (x - ξ) : ℂ))).re) at hr
  have hi := tangentKernel_scaled_test hΛ harm θ θ hδ ξ ξ
  rw [hi] at hr
  convert hr using 1
  funext k
  exact (pairForm_mollified_self_re θ hδ (F (σ k)) ξ).symm

lemma tendsto_mollified_weighted_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {F : ℕ → Space → H} {ℓ : ℝ}
    (hF : TangentData F ℓ) {σ : ℕ → ℕ} {Λ : (Space → ℂ) → (Space → ℂ) → ℂ}
    (hΛ : IsTangentForm Λ)
    (lim : ∀ φ h, IsTest φ → IsTest h → Tendsto (fun k => pairForm (F (σ k)) φ h) atTop (𝓝 (Λ φ h)))
    (harm : ∀ φ h, IsTest φ → IsTest h → Λ (Δ φ) h = 0 ∧ Λ φ (Δ h) = 0)
    (θ : Mollifier) {δ : ℝ} (hδ : 0 < δ) {ψ : Space → ℝ}
    (hψc : Continuous ψ) (hψs : HasCompactSupport ψ) :
    Tendsto (fun k => ∫ ξ, ψ ξ * ‖(θ.scaled δ ⋆ F (σ k)) ξ‖ ^ 2) atTop
      (𝓝 (∫ ξ, ψ ξ * (tangentKernel θ Λ ξ ξ).re)) := by
  let κ := θ.scale hδ
  obtain ⟨Rψ, hRψ⟩ := hψs.isCompact.isBounded.subset_closedBall (0 : Space)
  obtain ⟨Rκ, hRκ⟩ := κ.compact.isCompact.isBounded.subset_closedBall (0 : Space)
  obtain ⟨C₀, hC₀⟩ := pairForm_bound_of_grow hF (Rψ + Rκ)
  let C := max C₀ 0
  let N := (eLpNorm (κ.test 0) 2 volume).toReal
  let Q := C * N * N
  have hC : 0 ≤ C := le_max_right _ _
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hbase (ξ : Space) : testTranslate (κ.test 0) ξ = κ.test ξ := by
    funext x
    simp [testTranslate, Mollifier.test]
  have hκ0s : tsupport (κ.test 0) ⊆ Metric.closedBall 0 Rκ := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    apply hRκ
    by_contra hn
    apply hx
    simp [Mollifier.test, image_eq_zero_of_notMem_tsupport hn]
  have hpair (i : ℕ) (ξ : Space) (hξ : ξ ∈ tsupport ψ) :
      ‖(θ.scaled δ ⋆ F i) ξ‖ ^ 2 ≤ Q := by
    have hξR : ‖ξ‖ ≤ Rψ := by simpa using hRψ hξ
    have hs : tsupport (κ.test ξ) ⊆ Metric.closedBall 0 (Rψ + Rκ) := by
      rw [← hbase ξ]
      simpa [add_comm] using testTranslate_support_of_norm hκ0s hξR
    have hb : ‖pairForm (F i) (κ.test ξ) (κ.test ξ)‖ ≤
        C * (eLpNorm (κ.test ξ) 2 volume).toReal * (eLpNorm (κ.test ξ) 2 volume).toReal :=
      (hC₀ i (κ.test ξ) (κ.test ξ) (κ.test_isTest ξ) (κ.test_isTest ξ) hs hs).trans (by
        gcongr
        exact le_max_left _ _)
    have hn : eLpNorm (κ.test ξ) 2 volume = eLpNorm (κ.test 0) 2 volume := by
      rw [← hbase ξ]
      exact eLpNorm_testTranslate (κ.test_isTest 0) ξ
    rw [hn] at hb
    have hb' : ‖pairForm (F i) (κ.test ξ) (κ.test ξ)‖ ≤ Q := hb
    rw [← pairForm_mollified_self_re θ hδ (F i) ξ]
    have hr := Complex.abs_re_le_norm (pairForm (F i) (κ.test ξ) (κ.test ξ))
    exact (le_abs_self _).trans (hr.trans hb')
  have hmeas (k : ℕ) : AEStronglyMeasurable
      (fun ξ => ψ ξ * ‖(θ.scaled δ ⋆ F (σ k)) ξ‖ ^ 2) := by
    have hc : AEStronglyMeasurable (θ.scaled δ ⋆ F (σ k)) volume :=
      κ.smooth.continuous.aestronglyMeasurable.convolution
        (ContinuousLinearMap.lsmul ℝ ℝ) (hF.meas _)
    exact hψc.aestronglyMeasurable.mul (hc.norm.pow 2)
  obtain ⟨M, hM⟩ := hψc.bounded_above_of_compact_support hψs
  have hMn : 0 ≤ M := (norm_nonneg (ψ 0)).trans (hM 0)
  let bound : Space → ℝ := (tsupport ψ).indicator (fun _ => M * Q)
  have hbound_int : Integrable bound := by
    dsimp [bound]
    exact (integrableOn_const hψs.measure_lt_top.ne).integrable_indicator hψs.measurableSet
  apply tendsto_integral_filter_of_dominated_convergence bound
  · exact Filter.Eventually.of_forall hmeas
  · filter_upwards [] with k
    apply ae_of_all
    intro ξ
    dsimp [bound]
    by_cases hξ : ξ ∈ tsupport ψ
    · rw [indicator_of_mem hξ, abs_mul,
        abs_of_nonneg (sq_nonneg ‖(θ.scaled δ ⋆ F (σ k)) ξ‖)]
      exact mul_le_mul (by simpa using hM ξ) (hpair _ ξ hξ) (sq_nonneg _) hMn
    · rw [indicator_of_notMem hξ, image_eq_zero_of_notMem_tsupport hξ]
      simp
  · exact hbound_int
  · apply ae_of_all
    intro ξ
    by_cases hξ : ξ ∈ tsupport ψ
    · exact (tendsto_mollified_norm_sq (ℓ := ℓ) hΛ lim harm θ hδ ξ).const_mul (ψ ξ)
    · simp [image_eq_zero_of_notMem_tsupport hξ]

lemma tendsto_weighted_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {F : ℕ → Space → H} {ℓ : ℝ}
    (hF : TangentData F ℓ) {σ : ℕ → ℕ} {Λ : (Space → ℂ) → (Space → ℂ) → ℂ}
    (hΛ : IsTangentForm Λ)
    (lim : ∀ φ h, IsTest φ → IsTest h → Tendsto (fun k => pairForm (F (σ k)) φ h) atTop (𝓝 (Λ φ h)))
    (harm : ∀ φ h, IsTest φ → IsTest h → Λ (Δ φ) h = 0 ∧ Λ φ (Δ h) = 0)
    (θ : Mollifier) {ψ : Space → ℝ} (hψc : Continuous ψ) (hψs : HasCompactSupport ψ) :
    Tendsto (fun k => ∫ ξ, ψ ξ * ‖F (σ k) ξ‖ ^ 2) atTop
      (𝓝 (∫ ξ, ψ ξ * (tangentKernel θ Λ ξ ξ).re)) := by
  obtain ⟨C, hC, happrox⟩ := integral_norm_sq_mollifier_approx hF θ hψc hψs
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ := min 1 (ε / (2 * (C + 1)))
  have hC1 : 0 < C + 1 := by linarith
  have hδ0 : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : δ ≤ ε / (2 * (C + 1)) := min_le_right _ _
  have hCδ : C * δ < ε / 2 := by
    calc
      C * δ ≤ C * (ε / (2 * (C + 1))) := mul_le_mul_of_nonneg_left hδε hC
      _ = (C / (C + 1)) * (ε / 2) := by
        field_simp [hC1.ne']
        <;> ring
      _ < 1 * (ε / 2) := mul_lt_mul_of_pos_right ((div_lt_one hC1).mpr (by linarith)) (by positivity)
      _ = ε / 2 := one_mul _
  have hconv := tendsto_mollified_weighted_norm_sq hF hΛ lim harm θ hδ0 hψc hψs
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hconv) (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have ha := happrox (σ n) δ ⟨hδ0, hδ1⟩
  have hb := hN n hn
  calc
    dist (∫ ξ, ψ ξ * ‖F (σ n) ξ‖ ^ 2)
        (∫ ξ, ψ ξ * (tangentKernel θ Λ ξ ξ).re) ≤
      dist (∫ ξ, ψ ξ * ‖F (σ n) ξ‖ ^ 2)
          (∫ ξ, ψ ξ * ‖(θ.scaled δ ⋆ F (σ n)) ξ‖ ^ 2) +
        dist (∫ ξ, ψ ξ * ‖(θ.scaled δ ⋆ F (σ n)) ξ‖ ^ 2)
          (∫ ξ, ψ ξ * (tangentKernel θ Λ ξ ξ).re) := dist_triangle _ _ _
    _ ≤ C * δ + ε / 2 := add_le_add (by simpa [Real.dist_eq] using ha) hb.le
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hCδ (le_refl _)
    _ = ε := by ring

end ThermalCrystals.Ground.HarmonicTangent
