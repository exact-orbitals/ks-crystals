module

public import ThermalCrystals.Ground.SolidHarmonicDerivatives
public import ThermalCrystals.Ground.PartialWaveLift

/-! # Polar coordinates for the degree lift

The degree-`(d,a)` lift `z ↦ ‖X‖^{-d} [U(·, y)]_{d,a}(‖X‖)` sends data on the physical chart
`Chart 0 = ℝ³ × ℝ³` to data on the joint chart `Chart d = ℝ^{2d+3} × ℝ³` that are radial in
the first factor. The map `(X, y, ω) ↦ (‖X‖ ω, y)` from `Chart d × S²` to `Chart 0` does not
charge null sets, so the lift respects almost-everywhere equality, and almost every sphere
slice of locally integrable data is integrable. Polar coordinates in both charts give the
integrability of the lift and the identity
`∫ K · lift V = c_d ∫ K(ι x, y) Y_{d,a}(x) V(x, y)` for tests `K` radial in the first factor.
-/

@[expose] public noncomputable section
open Set Metric Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal

namespace ThermalCrystals.Ground.AxisBootstrap

variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The degree-`(d,a)` lift `z ↦ ‖X‖^{-d} [U(·, y)]_{d,a}(‖X‖)` of a function of two
tags. -/
def degreeLift (d : ℕ) (a : Fin (2 * d + 1)) (U : Phys × Phys → H) (z : Chart d) : H :=
  (‖z.1‖⁻¹ ^ d) • angCoeff ⟨d, a⟩ (fun x => U (x, z.2)) ‖z.1‖

/-- The map `(X, y, ω) ↦ (‖X‖ ω, y)`. -/
def sphereMap (d : ℕ) (p : Chart d × sphere (0 : Phys) 1) : Phys × Phys :=
  (‖p.1.1‖ • (p.2 : Phys), p.1.2)

theorem measurable_sphereMap : Measurable (sphereMap d) :=
  ((measurable_norm.comp (measurable_fst.comp measurable_fst)).smul
    (measurable_subtype_coe.comp measurable_snd)).prodMk (measurable_snd.comp measurable_fst)

private theorem measurable_slice : Measurable fun p : (ℝ × Phys) × sphere (0 : Phys) 1 =>
    ((p.1.1 • (p.2 : Phys), p.1.2) : Phys × Phys) :=
  ((measurable_fst.comp measurable_fst).smul (measurable_subtype_coe.comp measurable_snd)).prodMk
    (measurable_snd.comp measurable_fst)

/-! ## Polar coordinates in the two charts -/

/-- Polar coordinates in the first factor of the joint chart. -/
theorem lintegral_chart_radial {G : ℝ → Phys → ℝ≥0∞} (hG : Measurable (Function.uncurry G)) :
    ∫⁻ z : Chart d, G ‖z.1‖ z.2 =
      partialWaveArea d * ∫⁻ y : Phys, ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (2*d+2)) * G r y := by
  have hm : Measurable fun z : Chart d => G ‖z.1‖ z.2 :=
    hG.comp ((measurable_norm.comp measurable_fst).prodMk measurable_snd)
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ hm.aemeasurable,
    ← lintegral_const_mul' _ _ (partialWaveArea_ne_top d)]
  refine lintegral_congr fun y => ?_
  exact partialWave_lintegral_radial d (G := fun r => G r y)
    (hG.comp (measurable_id.prodMk measurable_const))

/-- Polar coordinates in the first factor of the physical chart. -/
theorem lintegral_phys_polar {g : Phys × Phys → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, g p = ∫⁻ y : Phys, ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ 2) * ∫⁻ ω, g (r • (ω : Phys), y) ∂sphMeasure := by
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ hg.aemeasurable]
  exact lintegral_congr fun y =>
    lintegral_polar_radial (hg.comp (measurable_id.prodMk measurable_const))

/-- A radial weight `w` with `r^{2d+2} w(r) ≤ C r²` turns sphere slices on the joint chart into
an integral over the physical chart. -/
theorem lintegral_sphereMap_le {g : Phys × Phys → ℝ≥0∞} (hg : Measurable g) {w : ℝ → ℝ≥0∞}
    (hw : Measurable w) {C : ℝ≥0∞} (hCt : C ≠ ∞)
    (hC : ∀ r : ℝ, 0 < r → ENNReal.ofReal (r ^ (2*d+2)) * w r ≤ C * ENNReal.ofReal (r ^ 2)) :
    ∫⁻ z : Chart d, w ‖z.1‖ * ∫⁻ ω, g (sphereMap d (z, ω)) ∂sphMeasure ≤
      partialWaveArea d * C * ∫⁻ p, g p := by
  let G : ℝ → Phys → ℝ≥0∞ := fun r y => w r * ∫⁻ ω, g (r • (ω : Phys), y) ∂sphMeasure
  have hG : Measurable (Function.uncurry G) :=
    (hw.comp measurable_fst).mul (hg.comp measurable_slice).lintegral_prod_right'
  calc ∫⁻ z : Chart d, w ‖z.1‖ * ∫⁻ ω, g (sphereMap d (z, ω)) ∂sphMeasure
      = ∫⁻ z : Chart d, G ‖z.1‖ z.2 := rfl
    _ = partialWaveArea d * ∫⁻ y : Phys, ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (2*d+2)) * G r y := lintegral_chart_radial hG
    _ ≤ partialWaveArea d * ∫⁻ y : Phys, C * ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ 2) * ∫⁻ ω, g (r • (ω : Phys), y) ∂sphMeasure := by
      refine mul_le_mul_of_nonneg_left (lintegral_mono fun y => ?_) (zero_le)
      rw [← lintegral_const_mul' _ _ hCt]
      refine setLIntegral_mono' measurableSet_Ioi fun r hr => ?_
      simp only [G]
      rw [← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hC r hr) (zero_le)
    _ = partialWaveArea d * C * ∫⁻ p, g p := by
      rw [lintegral_const_mul' _ _ hCt, lintegral_phys_polar hg, mul_assoc]

/-! ## Null sets and sphere slices -/

/-- The map `(X, y, ω) ↦ (‖X‖ ω, y)` pulls null sets back to null sets. -/
theorem sphereMap_null {N : Set (Phys × Phys)} (h0 : volume N = 0) :
    ((volume : Measure (Chart d)).prod sphMeasure) (sphereMap d ⁻¹' N) = 0 := by
  obtain ⟨M, hNM, hMm, hM0⟩ := exists_measurable_superset_of_null h0
  refine measure_mono_null (preimage_mono hNM) ?_
  have hg : Measurable (M.indicator (1 : Phys × Phys → ℝ≥0∞)) := measurable_one.indicator hMm
  let w : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (1 + r ^ (2*d))⁻¹
  have hw : Measurable w :=
    ENNReal.measurable_ofReal.comp (by fun_prop : Measurable fun r : ℝ => (1 + r ^ (2*d))⁻¹)
  have hle := lintegral_sphereMap_le (d := d) hg hw ENNReal.one_ne_top fun r hr => by
    rw [← ENNReal.ofReal_mul (by positivity), one_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have : r ^ (2*d+2) = r ^ 2 * r ^ (2*d) := by ring
    nlinarith [pow_pos hr 2, pow_pos hr (2*d)]
  rw [lintegral_indicator_one hMm, hM0, mul_zero] at hle
  have hmF : Measurable fun z : Chart d =>
      w ‖z.1‖ * ∫⁻ ω, M.indicator 1 (sphereMap d (z, ω)) ∂sphMeasure :=
    (hw.comp (measurable_norm.comp measurable_fst)).mul
      (hg.comp measurable_sphereMap).lintegral_prod_right'
  have hz := (lintegral_eq_zero_iff hmF).1 (le_antisymm hle (zero_le))
  rw [Measure.prod_apply (measurable_sphereMap hMm)]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [hz] with z hz'
  have hwz : w ‖z.1‖ ≠ 0 := by
    simp only [w, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have h := (mul_eq_zero.1 hz').resolve_left hwz
  rw [← lintegral_indicator_one (measurable_prodMk_left (measurable_sphereMap hMm))]
  exact h

/-- The sphere-slice map is quasi-measure-preserving. -/
theorem quasiMeasurePreserving_sphereMap :
    QuasiMeasurePreserving (sphereMap d) ((volume : Measure (Chart d)).prod sphMeasure)
      volume :=
  ⟨measurable_sphereMap.aemeasurable, Measure.AbsolutelyContinuous.mk fun N hN h0 => by
    rw [Measure.map_apply measurable_sphereMap hN]
    exact sphereMap_null h0⟩

/-- Almost everywhere equal data have almost everywhere equal sphere slices. -/
theorem ae_sphereSlice_eq {δ : Type*} {V V' : Phys × Phys → δ} (h : V =ᵐ[volume] V') :
    ∀ᵐ z ∂(volume : Measure (Chart d)),
      (fun ω : sphere (0 : Phys) 1 => V (‖z.1‖ • (ω : Phys), z.2)) =ᵐ[sphMeasure]
        fun ω => V' (‖z.1‖ • (ω : Phys), z.2) :=
  Measure.ae_ae_of_ae_prod (quasiMeasurePreserving_sphereMap.ae_eq_comp h)

/-- The lift respects almost-everywhere equality. -/
theorem degreeLift_congr_ae (a : Fin (2 * d + 1)) {V V' : Phys × Phys → H}
    (h : V =ᵐ[volume] V') : degreeLift d a V =ᵐ[volume] degreeLift d a V' := by
  filter_upwards [ae_sphereSlice_eq (d := d) h] with z hz
  unfold degreeLift angCoeff
  congr 1
  exact integral_congr_ae (hz.mono fun ω h => by simp only at h ⊢; rw [h])

/-- The lift of almost everywhere strongly measurable data is almost everywhere strongly
measurable. -/
theorem aestronglyMeasurable_degreeLift (a : Fin (2 * d + 1)) {V : Phys × Phys → H}
    (hV : AEStronglyMeasurable V volume) : AEStronglyMeasurable (degreeLift d a V) volume := by
  have h1 : AEStronglyMeasurable (fun p : Chart d × sphere (0 : Phys) 1 =>
      Yk ⟨d, a⟩ p.2 • V (sphereMap d p)) ((volume : Measure (Chart d)).prod sphMeasure) :=
    ((continuous_Yk _).comp continuous_subtype_val |>.comp continuous_snd).aestronglyMeasurable.smul
      (hV.comp_quasiMeasurePreserving quasiMeasurePreserving_sphereMap)
  exact ((measurable_norm.comp measurable_fst).inv.pow_const d).aestronglyMeasurable.smul
    h1.integral_prod_right'

/-! ## Slices on the chart balls -/

theorem sphereMap_mem_ball {ρ : ℝ} {z : Chart d} (hz : z ∈ ball (0 : Chart d) ρ)
    (ω : sphere (0 : Phys) 1) :
    ((‖z.1‖ • (ω : Phys), z.2) : Phys × Phys) ∈ ball (0 : Chart 0) ρ := by
  rw [mem_ball_zero_iff] at hz ⊢
  rw [Prod.norm_def] at hz ⊢
  simpa only [norm_smul, norm_norm, norm_eq_of_mem_sphere ω, mul_one] using hz

theorem degreeLift_indicator (a : Fin (2 * d + 1)) {ρ : ℝ} {z : Chart d}
    (hz : z ∈ ball (0 : Chart d) ρ) (V : Phys × Phys → H) :
    degreeLift d a ((ball (0 : Chart 0) ρ).indicator V) z = degreeLift d a V z := by
  unfold degreeLift angCoeff
  simp only [indicator_of_mem (sphereMap_mem_ball hz _)]

/-! ## Integrability -/

/-- A strongly measurable representative of the ball restriction of integrable data. -/
private theorem exists_rep {E : Type*} [NormedAddCommGroup E] {ρ : ℝ} {V : Phys × Phys → E}
    (hV : IntegrableOn V (ball (0 : Chart 0) ρ)) :
    ∃ W : Phys × Phys → E, StronglyMeasurable W ∧ Integrable W ∧
      (ball (0 : Chart 0) ρ).indicator V =ᵐ[volume] W := by
  have hW : Integrable ((ball (0 : Chart 0) ρ).indicator V) :=
    hV.integrable_indicator measurableSet_ball
  exact ⟨_, hW.1.stronglyMeasurable_mk, hW.congr hW.1.ae_eq_mk, hW.1.ae_eq_mk⟩

/-- The lift of data integrable on the physical ball is integrable on the joint ball. -/
theorem integrableOn_degreeLift {ρ : ℝ} {V : Phys × Phys → H}
    (hV : IntegrableOn V (ball (0 : Chart 0) ρ)) (a : Fin (2 * d + 1)) :
    IntegrableOn (degreeLift d a V) (ball (0 : Chart d) ρ) := by
  obtain ⟨W, hWm, hWi, hVW⟩ := exists_rep hV
  obtain ⟨CY₀, hCY₀⟩ := exists_bound_Yk ⟨d, a⟩
  set CY := max CY₀ 0
  have hCY : 0 ≤ CY := le_max_right _ _
  have hg : Measurable fun p => ‖W p‖ₑ := hWm.eNorm
  let w : ℝ → ℝ≥0∞ := (Iio ρ).indicator fun r => ENNReal.ofReal (r⁻¹ ^ d * CY)
  have hw : Measurable w := (ENNReal.measurable_ofReal.comp
    ((measurable_id.inv.pow_const d).mul measurable_const)).indicator measurableSet_Iio
  have hle := lintegral_sphereMap_le (d := d) hg hw (C := ENNReal.ofReal (ρ ^ d * CY))
    ENNReal.ofReal_ne_top fun r hr => by
      by_cases hrρ : r < ρ
      · simp only [w, indicator_of_mem (show r ∈ Iio ρ from hrρ)]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul' (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have e : r ^ (2*d+2) * (r⁻¹ ^ d * CY) = r ^ d * CY * r ^ 2 := by
          rw [show r ^ (2*d+2) * (r⁻¹ ^ d * CY) = (r * r⁻¹) ^ d * (r ^ d * CY * r ^ 2) by ring,
            mul_inv_cancel₀ hr.ne', one_pow, one_mul]
        rw [e]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hr.le hrρ.le _) hCY) (by positivity)
      · simp [w, indicator_of_notMem (show r ∉ Iio ρ from hrρ)]
  have hfin : ∫⁻ z : Chart d, w ‖z.1‖ * ∫⁻ ω, ‖W (sphereMap d (z, ω))‖ₑ ∂sphMeasure < ∞ :=
    hle.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top (partialWaveArea_ne_top d).lt_top
      ENNReal.ofReal_lt_top) hWi.2)
  have hW1 : IntegrableOn (degreeLift d a W) (ball (0 : Chart d) ρ) := by
    refine ⟨(aestronglyMeasurable_degreeLift a hWm.aestronglyMeasurable).restrict, ?_⟩
    refine lt_of_le_of_lt ((setLIntegral_mono' measurableSet_ball fun z hz => ?_).trans
      (setLIntegral_le_lintegral _ _)) hfin
    have hzρ : ‖z.1‖ < ρ := lt_of_le_of_lt (norm_fst_le z) (mem_ball_zero_iff.1 hz)
    simp only [w, indicator_of_mem (show ‖z.1‖ ∈ Iio ρ from hzρ)]
    rw [ENNReal.ofReal_mul (by positivity), mul_assoc, degreeLift, eNorm_smul,
      Real.eNorm_eq_ofReal (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (zero_le)
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ω => ?_
    rw [eNorm_smul, Real.eNorm_eq_ofReal_abs]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ((hCY₀ ω).trans (le_max_left _ _)))
      (zero_le)
  refine (hW1.congr_fun_ae ?_).congr_fun (fun z hz => degreeLift_indicator a hz V)
    measurableSet_ball
  exact ae_restrict_of_ae (degreeLift_congr_ae a hVW).symm

end ThermalCrystals.Ground.AxisBootstrap
