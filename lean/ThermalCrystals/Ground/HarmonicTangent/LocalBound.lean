import ThermalCrystals.Ground.HarmonicTangent.Basic

noncomputable section
namespace ThermalCrystals.Ground.HarmonicTangent

open MeasureTheory Filter Topology Set
open scoped Laplacian ContDiff Convolution InnerProductSpace ENNReal

lemma integrable_smul_of_memLp_two {α H : Type*} [MeasurableSpace α]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {μ : Measure α} {φ : α → ℂ} {F : α → H} (hφ : MemLp φ 2 μ) (hF : MemLp F 2 μ) :
    Integrable (fun x => φ x • F x) μ := by
  have h := hφ.smul hF (r := (1 : ℝ≥0∞))
  exact memLp_one_iff_integrable.mp h

lemma norm_integral_smul_le_two {α H : Type*} [MeasurableSpace α]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {μ : Measure α} {φ : α → ℂ} {F : α → H} (hφ : MemLp φ 2 μ) (hF : MemLp F 2 μ) :
    ‖∫ x, φ x • F x ∂μ‖ ≤ (eLpNorm φ 2 μ).toReal * (eLpNorm F 2 μ).toReal := by
  have hi : Integrable (fun x => φ x • F x) μ := integrable_smul_of_memLp_two hφ hF
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (ae_of_all _ (fun x => norm_nonneg (φ x))) (ae_of_all _ (fun x => norm_nonneg (F x)))
    hφ.norm hF.norm
  have hφ' := eLpNorm_two_toReal_sq μ φ hφ
  have hF' := eLpNorm_two_toReal_sq μ F hF
  have hp : 0 ≤ (eLpNorm φ 2 μ).toReal := ENNReal.toReal_nonneg
  have hq : 0 ≤ (eLpNorm F 2 μ).toReal := ENNReal.toReal_nonneg
  have sqrtφ : (∫ x, ‖φ x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = (eLpNorm φ 2 μ).toReal := by
    norm_num at hφ' ⊢
    rw [← hφ', ← Real.rpow_natCast ((eLpNorm φ 2 μ).toReal) 2]
    rw [← Real.rpow_mul hp]
    norm_num
  have sqrtF : (∫ x, ‖F x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = (eLpNorm F 2 μ).toReal := by
    norm_num at hF' ⊢
    rw [← hF', ← Real.rpow_natCast ((eLpNorm F 2 μ).toReal) 2]
    rw [← Real.rpow_mul hq]
    norm_num
  calc
    ‖∫ x, φ x • F x ∂μ‖ ≤ ∫ x, ‖φ x • F x‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ x, ‖φ x‖ * ‖F x‖ ∂μ := by simp only [norm_smul]
    _ ≤ _ := h
    _ = _ := by rw [sqrtφ, sqrtF]

lemma memLp_two_restrict_of_lintegral {α H : Type*} [MeasurableSpace α]
    [NormedAddCommGroup H] {μ : Measure α} {s : Set α} {F : α → H}
    (hF : AEStronglyMeasurable F μ) {A : ℝ≥0∞} (hA : A ≠ ⊤)
    (hbound : ∫⁻ x in s, ‖F x‖ₑ ^ 2 ∂μ ≤ A) : MemLp F 2 (μ.restrict s) := by
  change eLpNorm F 2 (μ.restrict s) < ⊤
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hF.restrict]
  simp only [ENNReal.toReal_ofNat]
  rw [ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  simp only [ENNReal.rpow_two]
  exact hbound.trans_lt (Ne.lt_top hA)

lemma integrable_test_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {F : ℕ → Space → H} {ℓ : ℝ} (hF : TangentData F ℓ)
    (i : ℕ) {φ : Space → ℂ} (hφ : IsTest φ) : Integrable (fun x => φ x • F i x) := by
  obtain ⟨C, p, hgrow⟩ := hF.grow
  obtain ⟨R, hR⟩ := hφ.2.isCompact.isBounded.subset_closedBall (0 : Space)
  let S := max 1 R + 1
  have hS1 : 1 ≤ S := by dsimp [S]; linarith [le_max_left 1 R]
  have hRS : tsupport φ ⊆ Metric.ball (0 : Space) S := by
    intro x hx
    have hxR : ‖x‖ ≤ R := by simpa using hR hx
    have hxS : ‖x‖ < S := by dsimp [S]; linarith [le_max_right 1 R]
    simpa using hxS
  have hmem : MemLp (F i) 2 (volume.restrict (Metric.ball 0 S)) := by
    apply memLp_two_restrict_of_lintegral (hF.meas i)
      (A := ENNReal.ofReal (max C 0 * S ^ p)) ENNReal.ofReal_ne_top
    exact (hgrow i S hS1).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)))
  have hφr := hφ.memLp.restrict (Metric.ball 0 S)
  have hi : Integrable (fun x => φ x • F i x) (volume.restrict (Metric.ball 0 S)) :=
    integrable_smul_of_memLp_two hφr hmem
  have hind : Integrable ((Metric.ball 0 S).indicator (fun x => φ x • F i x)) :=
    (integrable_indicator_iff measurableSet_ball).mpr hi
  apply hind.congr
  filter_upwards with x
  by_cases hx : x ∈ Metric.ball (0 : Space) S
  · simp [Set.indicator_of_mem hx]
  · have hxt : x ∉ tsupport φ := fun hxt => hx (hRS hxt)
    simp [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hxt]

lemma pairForm_sub_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (F : Space → H) (φ ψ h : Space → ℂ)
    (hφ : Integrable (fun x => φ x • F x)) (hψ : Integrable (fun x => ψ x • F x)) :
    pairForm F (φ - ψ) h = pairForm F φ h - pairForm F ψ h := by
  simp only [pairForm, Pi.sub_apply, sub_smul]
  rw [integral_sub hφ hψ, inner_sub_right]

lemma pairForm_sub_right {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (F : Space → H) (φ h k : Space → ℂ)
    (hh : Integrable (fun x => h x • F x)) (hk : Integrable (fun x => k x • F x)) :
    pairForm F φ (h - k) = pairForm F φ h - pairForm F φ k := by
  simp only [pairForm, Pi.sub_apply, sub_smul]
  rw [integral_sub hh hk, inner_sub_left]

lemma pairForm_bound_of_grow {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {F : ℕ → Space → H} {ℓ : ℝ} (hF : TangentData F ℓ) :
    ∀ R : ℝ, ∃ C : ℝ, ∀ i φ h, IsTest φ → IsTest h →
      tsupport φ ⊆ Metric.closedBall 0 R → tsupport h ⊆ Metric.closedBall 0 R →
      ‖pairForm (F i) φ h‖ ≤ C * (eLpNorm φ 2 volume).toReal * (eLpNorm h 2 volume).toReal := by
  obtain ⟨C₀, p, hgrow₀⟩ := hF.grow
  let Cg := max C₀ 0
  have hC : 0 ≤ Cg := le_max_right _ _
  have hgrow : ∀ i, ∀ R ≥ (1 : ℝ),
      ∫⁻ x in Metric.ball 0 R, ‖F i x‖ₑ ^ 2 ≤ ENNReal.ofReal (Cg * R ^ p) := by
    intro i R hR
    exact (hgrow₀ i R hR).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)))
  intro R
  let S := max 1 R + 1
  have hS1 : 1 ≤ S := by dsimp [S]; linarith [le_max_left 1 R]
  have hRS : Metric.closedBall (0 : Space) R ⊆ Metric.ball 0 S := by
    intro x hx
    have hxR : ‖x‖ ≤ R := by simpa using hx
    have hxS : ‖x‖ < S := by
      have := le_max_right 1 R
      dsimp [S]
      linarith
    simpa using hxS
  have hmem (i : ℕ) : MemLp (F i) 2 (volume.restrict (Metric.ball 0 S)) := by
    apply memLp_two_restrict_of_lintegral (hF.meas i)
      (A := ENNReal.ofReal (Cg * S ^ p)) ENNReal.ofReal_ne_top
    exact hgrow i S hS1
  let A := (eLpNorm (F 0) 2 (volume.restrict (Metric.ball 0 S))).toReal
  let B := Real.sqrt (Cg * S ^ p)
  refine ⟨(Real.sqrt (Cg * S ^ p)) ^ 2, fun i φ h hφ hh hφs hhs => ?_⟩
  have hnormF : (eLpNorm (F i) 2 (volume.restrict (Metric.ball 0 S))).toReal ≤
      Real.sqrt (Cg * S ^ p) := by
    have hne : eLpNorm (F i) 2 (volume.restrict (Metric.ball 0 S)) ≠ ⊤ := (hmem i).eLpNorm_ne_top
    have hsq := eLpNorm_two_toReal_sq (volume.restrict (Metric.ball 0 S)) (F i) (hmem i)
    have hlin := hgrow i S hS1
    have hnonneg : 0 ≤ (eLpNorm (F i) 2 (volume.restrict (Metric.ball 0 S))).toReal :=
      ENNReal.toReal_nonneg
    have hreal : (∫ x in Metric.ball 0 S, ‖F i x‖ ^ 2) ≤ Cg * S ^ p := by
      rw [integral_eq_lintegral_of_nonneg_ae]
      · have heq : (∫⁻ x in Metric.ball 0 S, ENNReal.ofReal (‖F i x‖ ^ 2)) =
            ∫⁻ x in Metric.ball 0 S, ‖F i x‖ₑ ^ 2 := by
          apply lintegral_congr
          intro x
          rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
        rw [heq]
        have hfin0 := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by norm_num) (by norm_num)
          (hmem i)
        norm_num at hfin0
        have hle := (ENNReal.toReal_le_toReal hfin0.ne ENNReal.ofReal_ne_top).mpr hlin
        rwa [ENNReal.toReal_ofReal (mul_nonneg hC (Real.rpow_nonneg (by linarith) _))] at hle
      · exact ae_of_all _ (fun _ => sq_nonneg _)
      · exact ((memLp_two_iff_integrable_sq_norm (hF.meas i).restrict).mp (hmem i)).aestronglyMeasurable
    have hCS : 0 ≤ Cg * S ^ p := mul_nonneg hC (Real.rpow_nonneg (by linarith) _)
    have hsquare : (eLpNorm (F i) 2 (volume.restrict (Metric.ball 0 S))).toReal ^ 2 ≤
        (Real.sqrt (Cg * S ^ p)) ^ 2 := by
      rw [hsq, Real.sq_sqrt hCS]
      exact hreal
    exact (sq_le_sq₀ hnonneg (Real.sqrt_nonneg _)).mp hsquare
  have hφr : MemLp φ 2 (volume.restrict (Metric.ball 0 S)) := hφ.memLp.restrict _
  have hhr : MemLp h 2 (volume.restrict (Metric.ball 0 S)) := hh.memLp.restrict _
  have hφi : Integrable (fun x => φ x • F i x) (volume.restrict (Metric.ball 0 S)) :=
    integrable_smul_of_memLp_two hφr (hmem i)
  have hhi : Integrable (fun x => h x • F i x) (volume.restrict (Metric.ball 0 S)) :=
    integrable_smul_of_memLp_two hhr (hmem i)
  have hφint : (∫ x, φ x • F i x) = ∫ x in Metric.ball 0 S, φ x • F i x := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hxt : x ∉ tsupport φ := fun hxt => hx (hRS (hφs hxt))
    rw [image_eq_zero_of_notMem_tsupport hxt, zero_smul]
  have hhint : (∫ x, h x • F i x) = ∫ x in Metric.ball 0 S, h x • F i x := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hxt : x ∉ tsupport h := fun hxt => hx (hRS (hhs hxt))
    rw [image_eq_zero_of_notMem_tsupport hxt, zero_smul]
  rw [pairForm, hφint, hhint]
  calc
    ‖⟪(∫ x in Metric.ball 0 S, h x • F i x),
      (∫ x in Metric.ball 0 S, φ x • F i x)⟫_ℂ‖ ≤
        ‖∫ x in Metric.ball 0 S, h x • F i x‖ *
        ‖∫ x in Metric.ball 0 S, φ x • F i x‖ := norm_inner_le_norm _ _
    _ ≤ ((eLpNorm h 2 (volume.restrict (Metric.ball 0 S))).toReal *
        (eLpNorm (F i) 2 (volume.restrict (Metric.ball 0 S))).toReal) *
        ((eLpNorm φ 2 (volume.restrict (Metric.ball 0 S))).toReal *
        (eLpNorm (F i) 2 (volume.restrict (Metric.ball 0 S))).toReal) := by
      gcongr
      · exact norm_integral_smul_le_two hhr (hmem i)
      · exact norm_integral_smul_le_two hφr (hmem i)
    _ ≤ (eLpNorm h 2 volume).toReal * Real.sqrt (Cg * S ^ p) *
        ((eLpNorm φ 2 volume).toReal * Real.sqrt (Cg * S ^ p)) := by
      have hφle := ENNReal.toReal_mono hφ.memLp.eLpNorm_ne_top
        (eLpNorm_restrict_le φ 2 volume (Metric.ball 0 S))
      have hhle := ENNReal.toReal_mono hh.memLp.eLpNorm_ne_top
        (eLpNorm_restrict_le h 2 volume (Metric.ball 0 S))
      gcongr
      all_goals positivity
    _ = Real.sqrt (Cg * S ^ p) ^ 2 * (eLpNorm φ 2 volume).toReal *
        (eLpNorm h 2 volume).toReal := by ring

end ThermalCrystals.Ground.HarmonicTangent
