import ThermalCrystals.Ground.HarmonicTangent.Spec

noncomputable section
namespace ThermalCrystals.Ground.HarmonicTangent

open MeasureTheory Filter Topology Set
open scoped Laplacian ContDiff Convolution InnerProductSpace ENNReal Topology

set_option maxHeartbeats 800000

lemma sqrt_integral_norm_sq {α H : Type*} [MeasurableSpace α] [NormedAddCommGroup H]
    {μ : Measure α} {f : α → H} (hf : MemLp f 2 μ) :
    (∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = (eLpNorm f 2 μ).toReal := by
  have hs : (eLpNorm f 2 μ).toReal ^ 2 = ∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ := by
    simpa using eLpNorm_two_toReal_sq μ f hf
  have hn : 0 ≤ (eLpNorm f 2 μ).toReal := ENNReal.toReal_nonneg
  rw [← hs, ← Real.rpow_natCast ((eLpNorm f 2 μ).toReal) 2, ← Real.rpow_mul hn]
  norm_num

lemma integral_norm_sq_sub_bound {α H : Type*} [MeasurableSpace α] [Nonempty α]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {μ : Measure α}
    {ψ : α → ℝ} {F G : α → H} {M : ℝ}
    (hψ : AEStronglyMeasurable ψ μ) (hM : ∀ x, ‖ψ x‖ ≤ M)
    (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    |∫ x, ψ x * (‖F x‖ ^ 2 - ‖G x‖ ^ 2) ∂μ| ≤
      M * ((eLpNorm (F - G) 2 μ).toReal * (eLpNorm (F + G) 2 μ).toReal) := by
  let x₀ : α := Classical.arbitrary α
  have hMn : 0 ≤ M := (norm_nonneg (ψ x₀)).trans (hM x₀)
  have hpoint (x : α) : ‖F x‖ ^ 2 - ‖G x‖ ^ 2 =
      (⟪F x - G x, F x + G x⟫_ℂ).re := by
    rw [inner_sub_left, inner_add_right, inner_add_right]
    simp only [Complex.sub_re, Complex.add_re]
    have hc : ⟪G x, F x⟫_ℂ = starRingEnd ℂ ⟪F x, G x⟫_ℂ :=
      (inner_conj_symm (𝕜 := ℂ) (G x) (F x)).symm
    rw [hc]
    simp only [Complex.sub_re, Complex.add_re, RCLike.star_def, map_add, Complex.conj_re]
    have hFF : (⟪F x, F x⟫_ℂ).re = ‖F x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    have hGG : (⟪G x, G x⟫_ℂ).re = ‖G x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [hFF, hGG]
    ring
  have hprod : Integrable (fun x => ‖F x - G x‖ * ‖F x + G x‖) μ := by
    exact (hF.sub hG).norm.integrable_mul (hF.add hG).norm
  have hmaj : Integrable (fun x => M * (‖F x - G x‖ * ‖F x + G x‖)) μ := hprod.const_mul M
  have hpoint_le (x : α) : |ψ x * (‖F x‖ ^ 2 - ‖G x‖ ^ 2)| ≤
      M * (‖F x - G x‖ * ‖F x + G x‖) := by
    rw [hpoint, abs_mul]
    exact mul_le_mul (hM x) ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
      (abs_nonneg _) hMn
  have hmeas : AEStronglyMeasurable (fun x => ψ x * (‖F x‖ ^ 2 - ‖G x‖ ^ 2)) μ := by
    have hi : AEStronglyMeasurable (fun x => (⟪F x - G x, F x + G x⟫_ℂ).re) μ :=
      ((hF.sub hG).aestronglyMeasurable.inner (𝕜 := ℂ)
        (hF.add hG).aestronglyMeasurable).re
    exact (hψ.mul hi).congr (ae_of_all _ (fun x => by
      simpa only [Pi.mul_apply] using congrArg (fun r : ℝ => ψ x * r) (hpoint x).symm))
  have habs : Integrable (fun x => |ψ x * (‖F x‖ ^ 2 - ‖G x‖ ^ 2)|) μ :=
    (hmaj.mono' hmeas (by
      filter_upwards with x
      simpa only [Real.norm_eq_abs] using hpoint_le x)).abs
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (ae_of_all _ (fun x => norm_nonneg (F x - G x)))
    (ae_of_all _ (fun x => norm_nonneg (F x + G x))) (hF.sub hG).norm (hF.add hG).norm
  exact le_trans abs_integral_le_integral_abs
    (le_trans (integral_mono_ae habs hmaj (ae_of_all _ hpoint_le))
      (by
        rw [integral_const_mul]
        apply mul_le_mul_of_nonneg_left _ hMn
        rw [← sqrt_integral_norm_sq (hF.sub hG), ← sqrt_integral_norm_sq (hF.add hG)]
        convert hholder using 1 <;> norm_num))

lemma eLpNorm_two_toReal_le_sqrt {α H : Type*} [MeasurableSpace α] [NormedAddCommGroup H]
    {μ : Measure α} {s : Set α} {F : α → H} {C : ℝ}
    (hF : AEStronglyMeasurable F μ) (hs : MeasurableSet s) (hC : 0 ≤ C)
    (hbound : ∫⁻ x in s, ‖F x‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal C) :
    (eLpNorm F 2 (μ.restrict s)).toReal ≤ Real.sqrt C := by
  have hmem : MemLp F 2 (μ.restrict s) :=
    memLp_two_restrict_of_lintegral hF ENNReal.ofReal_ne_top hbound
  have hreal : (∫ x in s, ‖F x‖ ^ 2 ∂μ) ≤ C := by
    rw [integral_eq_lintegral_of_nonneg_ae]
    · have heq : (∫⁻ x in s, ENNReal.ofReal (‖F x‖ ^ 2) ∂μ) =
          ∫⁻ x in s, ‖F x‖ₑ ^ 2 ∂μ := by
        apply lintegral_congr
        intro x
        rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
      rw [heq]
      have hfin := hmem.eLpNorm_ne_top
      have hfin0 := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by norm_num) (by norm_num) hmem
      norm_num at hfin0
      have hle := (ENNReal.toReal_le_toReal hfin0.ne ENNReal.ofReal_ne_top).mpr hbound
      rwa [ENNReal.toReal_ofReal hC] at hle
    · exact ae_of_all _ (fun _ => sq_nonneg _)
    · exact ((memLp_two_iff_integrable_sq_norm hF.restrict).mp hmem).aestronglyMeasurable
  have hsq := eLpNorm_two_toReal_sq (μ.restrict s) F hmem
  apply (sq_le_sq₀ ENNReal.toReal_nonneg (Real.sqrt_nonneg _)).mp
  rw [hsq, Real.sq_sqrt hC]
  exact hreal

lemma integral_norm_sq_mollifier_approx {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {F : ℕ → Space → H} {ℓ : ℝ}
    (hF : TangentData F ℓ) (θ : Mollifier) {ψ : Space → ℝ}
    (hψc : Continuous ψ) (hψs : HasCompactSupport ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ δ ∈ Set.Ioc (0 : ℝ) 1,
      dist (∫ x, ψ x * ‖F i x‖ ^ 2) (∫ x, ψ x * ‖(θ.scaled δ ⋆ F i) x‖ ^ 2) ≤ C * δ := by
  obtain ⟨Cg₀, p, hgrow⟩ := hF.grow
  obtain ⟨R, hR⟩ := hψs.isCompact.isBounded.subset_closedBall (0 : Space)
  let S := max 1 R + 1
  let B := Metric.ball (0 : Space) S
  have hS1 : 1 ≤ S := by dsimp [S]; linarith [le_max_left 1 R]
  have hS0 : 0 < S := zero_lt_one.trans_le hS1
  have hψB : tsupport ψ ⊆ B := by
    intro x hx
    have hxR : ‖x‖ ≤ R := by simpa using hR hx
    have hxS : ‖x‖ < S := by dsimp [S]; linarith [le_max_right 1 R]
    simpa [B] using hxS
  obtain ⟨M, hM⟩ := hψc.bounded_above_of_compact_support hψs
  have hMn : 0 ≤ M := (norm_nonneg (ψ 0)).trans (hM 0)
  obtain ⟨Cm₀, hmoll⟩ := hF.moll θ S
  let Cg := max Cg₀ 0
  let Cm := max Cm₀ 0
  have hCg : 0 ≤ Cg := le_max_right _ _
  have hCm : 0 ≤ Cm := le_max_right _ _
  let A := Real.sqrt (Cg * S ^ p)
  let D := Real.sqrt Cm
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hgrad : 0 ≤ Cg * S ^ p := mul_nonneg hCg (Real.rpow_nonneg hS0.le _)
  have hFmem (i : ℕ) : MemLp (F i) 2 (volume.restrict B) := by
    apply memLp_two_restrict_of_lintegral (hF.meas i)
      (A := ENNReal.ofReal (Cg * S ^ p)) ENNReal.ofReal_ne_top
    exact (hgrow i S hS1).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hS0.le _)))
  have hFnorm (i : ℕ) : (eLpNorm (F i) 2 (volume.restrict B)).toReal ≤ A := by
    apply eLpNorm_two_toReal_le_sqrt (hF.meas i) measurableSet_ball hgrad
    exact (hgrow i S hS1).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hS0.le _)))
  have hGmeas (i : ℕ) {δ : ℝ} (hδ : 0 < δ) :
      AEStronglyMeasurable (θ.scaled δ ⋆ F i) volume :=
    (θ.scale hδ).smooth.continuous.aestronglyMeasurable.convolution
      (ContinuousLinearMap.lsmul ℝ ℝ) (hF.meas i)
  have hDbound (i : ℕ) {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) :
      ∫⁻ x in B, ‖(F i - θ.scaled δ ⋆ F i) x‖ₑ ^ 2 ≤ ENNReal.ofReal (Cm * δ ^ 2) :=
    (hmoll i δ hδ).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg δ)))
  have hDnorm (i : ℕ) {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) :
      (eLpNorm (F i - θ.scaled δ ⋆ F i) 2 (volume.restrict B)).toReal ≤ D * δ := by
    have hnorm := eLpNorm_two_toReal_le_sqrt ((hF.meas i).sub (hGmeas i hδ.1))
      measurableSet_ball (mul_nonneg hCm (sq_nonneg δ)) (hDbound i hδ)
    simpa only [D, Real.sqrt_mul hCm, Real.sqrt_sq hδ.1.le] using hnorm
  refine ⟨M * (D * (2 * A + D)), by positivity, fun i δ hδ => ?_⟩
  let G := θ.scaled δ ⋆ F i
  have hDmem : MemLp (F i - G) 2 (volume.restrict B) :=
    memLp_two_restrict_of_lintegral ((hF.meas i).sub (hGmeas i hδ.1))
      ENNReal.ofReal_ne_top (hDbound i hδ)
  have hGmem : MemLp G 2 (volume.restrict B) := by
    simpa only [G, Pi.sub_apply, sub_sub_cancel] using (hFmem i).sub hDmem
  have hGreal : (eLpNorm G 2 (volume.restrict B)).toReal ≤
      (eLpNorm (F i) 2 (volume.restrict B)).toReal +
        (eLpNorm (F i - G) 2 (volume.restrict B)).toReal := by
    have ht := eLpNorm_sub_le (p := 2) (μ := volume.restrict B) (f := F i) (g := F i - G) (by norm_num)
    have ht' : eLpNorm G 2 (volume.restrict B) ≤
        eLpNorm (F i) 2 (volume.restrict B) + eLpNorm (F i - G) 2 (volume.restrict B) := by
      simpa only [Pi.sub_apply, sub_sub_cancel] using ht
    have ht'' := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨(hFmem i).eLpNorm_ne_top, hDmem.eLpNorm_ne_top⟩) ht'
    simpa only [ENNReal.toReal_add (hFmem i).eLpNorm_ne_top hDmem.eLpNorm_ne_top] using ht''
  have hSreal : (eLpNorm (F i + G) 2 (volume.restrict B)).toReal ≤
      (eLpNorm (F i) 2 (volume.restrict B)).toReal +
        (eLpNorm G 2 (volume.restrict B)).toReal := by
    have ht := eLpNorm_add_le (p := 2) (μ := volume.restrict B) (f := F i) (g := G) (by norm_num)
    have ht' := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨(hFmem i).eLpNorm_ne_top, hGmem.eLpNorm_ne_top⟩) ht
    simpa only [ENNReal.toReal_add (hFmem i).eLpNorm_ne_top hGmem.eLpNorm_ne_top] using ht'
  have hInt (K : Space → H) (hKmem : MemLp K 2 (volume.restrict B)) :
      Integrable (fun x => ψ x * ‖K x‖ ^ 2) := by
    have hKint : Integrable (fun x => ‖K x‖ ^ 2) (volume.restrict B) :=
      (memLp_two_iff_integrable_sq_norm hKmem.aestronglyMeasurable).mp hKmem
    have hψKint : Integrable (fun x => ψ x * ‖K x‖ ^ 2) (volume.restrict B) :=
      hKint.bdd_mul hψc.aestronglyMeasurable (ae_of_all _ (fun x => by simpa using hM x))
    have hind : Integrable (B.indicator (fun x => ψ x * ‖K x‖ ^ 2)) :=
      (integrable_indicator_iff measurableSet_ball).mpr hψKint
    apply hind.congr
    filter_upwards with x
    by_cases hx : x ∈ B
    · simp [indicator_of_mem hx]
    · have hxt : x ∉ tsupport ψ := fun hxt => hx (hψB hxt)
      simp [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hxt]
  have hglobal : (∫ x, ψ x * (‖F i x‖ ^ 2 - ‖G x‖ ^ 2)) =
      ∫ x in B, ψ x * (‖F i x‖ ^ 2 - ‖G x‖ ^ 2) := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hxt : x ∉ tsupport ψ := fun hxt => hx (hψB hxt)
    simp [image_eq_zero_of_notMem_tsupport hxt]
  rw [Real.dist_eq, ← integral_sub (hInt (F i) (hFmem i)) (hInt G hGmem)]
  have heq : (fun x => ψ x * ‖F i x‖ ^ 2 - ψ x * ‖G x‖ ^ 2) =
      fun x => ψ x * (‖F i x‖ ^ 2 - ‖G x‖ ^ 2) := by
    funext x
    ring
  rw [heq, hglobal]
  have hb := integral_norm_sq_sub_bound (μ := volume.restrict B) hψc.aestronglyMeasurable
    (fun x => hM x) (hFmem i) hGmem
  have hDle := hDnorm i hδ
  have hDle' : (eLpNorm (F i - G) 2 (volume.restrict B)).toReal ≤ D * δ := hDle
  have hδ0 : 0 ≤ δ := hδ.1.le
  have hδ1 : δ ≤ 1 := hδ.2
  have hSum : (eLpNorm (F i + G) 2 (volume.restrict B)).toReal ≤ 2 * A + D := by
    have hDD : (eLpNorm (F i - G) 2 (volume.restrict B)).toReal ≤ D := by
      calc
        _ ≤ D * δ := hDle'
        _ ≤ D * 1 := mul_le_mul_of_nonneg_left hδ1 hD
        _ = D := mul_one _
    have hF0 : 0 ≤ (eLpNorm (F i) 2 (volume.restrict B)).toReal := ENNReal.toReal_nonneg
    have hG0 : 0 ≤ (eLpNorm G 2 (volume.restrict B)).toReal := ENNReal.toReal_nonneg
    have hD0 : 0 ≤ (eLpNorm (F i - G) 2 (volume.restrict B)).toReal := ENNReal.toReal_nonneg
    have hFle := hFnorm i
    linarith
  calc
    _ ≤ M * ((eLpNorm (F i - G) 2 (volume.restrict B)).toReal *
        (eLpNorm (F i + G) 2 (volume.restrict B)).toReal) := hb
    _ ≤ M * ((D * δ) * (2 * A + D)) := by
      gcongr
    _ = M * (D * (2 * A + D)) * δ := by ring

end ThermalCrystals.Ground.HarmonicTangent
