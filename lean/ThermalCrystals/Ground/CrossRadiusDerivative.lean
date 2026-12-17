import ThermalCrystals.Ground.CompactPrimitive
import ThermalCrystals.Ground.CrossRadiusStatements
import ThermalCrystals.Ground.SlotPairingBound

/-! # Local weak-equation form of the compact-primitive derivative -/

noncomputable section

open MeasureTheory Set Metric Filter Topology MvPolynomial
open scoped ENNReal InnerProductSpace ContDiff Laplacian

namespace ThermalCrystals.Ground

open private compactPrimitive_tsupport radialMoment_eq_dilate integral_dilate
  radialMomentKernel_integrable radialMomentRate_integrable radialMomentKernel_hasDerivAt
  radialMomentRate_bound laplacian_comp_smul_real laplacian_hasCompactSupport laplacian_contDiff
  laplacian_eq_sum_dir from ThermalCrystals.Ground.CompactPrimitive

/-- The compact-primitive derivative needs the weak equation only for tests
supported in the ball containing the dilated primitive. -/
theorem radialMoment_hasDerivAt_of_local {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] {m : ℕ} {P : Phys → ℝ} {η : ℝ → ℝ} {r₁ r₂ R : ℝ}
    (hP : ContDiff ℝ ∞ P) (hΔ : Δ P = 0)
    (hhom : ∀ t > 0, ∀ x, P (t • x) = t ^ m * P x)
    (hη : ContDiff ℝ ∞ η) (hs : tsupport η ⊆ Icc r₁ r₂) (hr₁ : 0 < r₁)
    {F G : Phys → H} (hF : LocallyIntegrable F)
    (hweak : ∀ Φ : Phys → ℝ, ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
      tsupport Φ ⊆ ball (0 : Phys) R → (∫ x, Δ Φ x • F x) = ∫ x, Φ x • G x)
    {r : ℝ} (hr : 0 < r) (hrr₂ : r * r₂ < R) :
    HasDerivAt (radialMoment m P η F)
      (r ^ (1 - (m : ℤ)) • ∫ x, compactPrimitive m P η r₂ x • G (r • x)) r := by
  have hχ := compactPrimitive_smooth (m := m) hP hη hs hr₁
  have hcont : ContinuousOn (fun s : ℝ => s ^ (-(m : ℤ) - 4)) (Icc (r / 2) (2 * r)) :=
    continuousOn_id.zpow₀ _ fun s hs => Or.inl (by linarith [hs.1] : s ≠ 0)
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  obtain ⟨Cχ, hCχ⟩ := (laplacian_hasCompactSupport hχ.2).exists_bound_of_continuous
    (laplacian_contDiff hχ.1).continuous
  let B : Phys → ℝ := (closedBall (0 : Phys) (2 * r * r₂)).indicator
    (fun x => C₀ * Cχ * ‖F x‖)
  have hB : Integrable B := by
    change Integrable ((closedBall (0 : Phys) (2 * r * r₂)).indicator
      (fun x => C₀ * Cχ * ‖F x‖)) volume
    rw [integrable_indicator_iff (isCompact_closedBall (0 : Phys) (2 * r * r₂)).measurableSet]
    exact (hF.integrableOn_isCompact
      (isCompact_closedBall (0 : Phys) (2 * r * r₂))).norm.const_mul (C₀ * Cχ)
  have hmeas : ∀ᶠ s in 𝓝 r, AEStronglyMeasurable (radialMomentKernel m P η F s) volume := by
    filter_upwards [Ioi_mem_nhds hr] with s hspos
    exact (radialMomentKernel_integrable hP hη hs hr₁ hF hspos).aestronglyMeasurable
  have hD := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := radialMomentKernel m P η F) (F' := radialMomentRate m P η r₂ F)
    (x₀ := r) (s := Ioo (r / 2) (2 * r)) (bound := B)
    (Ioo_mem_nhds (by linarith) (by linarith)) hmeas
    (radialMomentKernel_integrable hP hη hs hr₁ hF hr)
    (radialMomentRate_integrable hP hη hs hr₁ hF hr).aestronglyMeasurable
    (ae_of_all _ fun x s hsI => radialMomentRate_bound hP hη hs hr₁ F hr hC₀ hCχ hsI x)
    hB
    (ae_of_all _ fun x s hsI => radialMomentKernel_hasDerivAt hP hΔ hhom hη hs hr₁ F
      (by linarith [hsI.1]) x)
  have hU : (fun s => ∫ x, radialMomentKernel m P η F s x) =ᶠ[𝓝 r] radialMoment m P η F := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    rw [radialMoment_eq_dilate m P η F hs]
    simp only [radialMomentKernel, integral_smul]
  have hder := hD.2.congr_of_eventuallyEq hU.symm
  rw [show (∫ x, radialMomentRate m P η r₂ F r x) =
    r ^ (-(m : ℤ) - 4) • ∫ x, Δ (compactPrimitive m P η r₂) (r⁻¹ • x) • F x by
      simp only [radialMomentRate, integral_smul]] at hder
  let Φ : Phys → ℝ := fun x => compactPrimitive m P η r₂ (r⁻¹ • x)
  have hΦ : ContDiff ℝ ∞ Φ := hχ.1.comp (contDiff_id.const_smul r⁻¹)
  have hΦc : HasCompactSupport Φ := hχ.2.comp_smul (inv_ne_zero hr.ne')
  have hΦsupp : tsupport Φ ⊆ ball (0 : Phys) R := by
    have hsub : tsupport Φ ⊆ (fun x : Phys => r⁻¹ • x) ⁻¹'
        tsupport (compactPrimitive m P η r₂) :=
      closure_minimal (fun y hy => subset_tsupport _ hy)
        ((isClosed_tsupport _).preimage (continuous_const_smul _))
    intro x hx
    have hxχ := compactPrimitive_tsupport (r₁ := r₁) hs (hsub hx)
    have hxle : ‖x‖ ≤ r * r₂ := by
      have hxN : ‖r⁻¹ • x‖ ≤ r₂ := by simpa using hxχ
      have hnorm : ‖r⁻¹ • x‖ = r⁻¹ * ‖x‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
      have hxeq : ‖x‖ = r * ‖r⁻¹ • x‖ := by
        rw [hnorm]
        field_simp
      rw [hxeq]
      exact mul_le_mul_of_nonneg_left hxN hr.le
    rw [mem_ball_zero_iff]
    exact hxle.trans_lt hrr₂
  have hw := hweak Φ hΦ hΦc hΦsupp
  have hlap : ∀ x, Δ Φ x = (r⁻¹) ^ 2 * Δ (compactPrimitive m P η r₂) (r⁻¹ • x) := by
    intro x
    exact congrFun (laplacian_comp_smul_real _ (hχ.1.of_le (by simp)) r⁻¹) x
  simp_rw [hlap, mul_smul] at hw
  rw [integral_smul] at hw
  have hIΔ : (∫ x, Δ (compactPrimitive m P η r₂) (r⁻¹ • x) • F x) =
      r ^ 2 • ∫ x, Φ x • G x := by
    have hc := congrArg (fun v : H => r ^ 2 • v) hw
    simpa only [smul_smul, ← mul_pow, mul_inv_cancel₀ hr.ne', one_pow, one_smul] using hc
  have hIG : (∫ x, Φ x • G x) = r ^ 3 • ∫ x, compactPrimitive m P η r₂ x • G (r • x) := by
    rw [integral_dilate _ G hr]
    simp only [smul_smul, mul_inv_cancel₀ (pow_ne_zero 3 hr.ne'), one_smul]
    rfl
  apply hder.congr_deriv
  rw [hIΔ, hIG]
  simp only [smul_smul]
  congr 1
  have h2 : r ^ 2 = r ^ (2 : ℤ) := by simp
  have h3 : r ^ 3 = r ^ (3 : ℤ) := by simp
  rw [h2, h3, ← zpow_add₀ hr.ne', ← zpow_add₀ hr.ne']
  congr 1
  push_cast
  ring

open private slotIface_singleIsometry from ThermalCrystals.Ground.SlotHarmonicInterface

private def crossRadiusSingleIsometryReal {ι : Type*} [DecidableEq ι] (H : ι → Type*)
    [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℝ (H k)] (k : ι) :
    H k →ₗᵢ[ℝ] lp H 2 where
  toLinearMap := lp.lsingle 2 k
  norm_map' := lp.norm_single (by norm_num) k

/-- The solid spherical harmonics are harmonic as functions on physical space. -/
theorem sphHarm_laplacian (m : ℕ) (a : Fin (2 * m + 1)) : Δ (sphHarm m a) = 0 := by
  funext x
  change Δ (peval (sphHarmPoly m a)) x = 0
  rw [laplacian_eq_sum_dir (contDiff_peval (sphHarmPoly m a)) x]
  have h : ∀ i : Fin 3,
      fderiv ℝ (fun y => fderiv ℝ (peval (sphHarmPoly m a)) y
        (EuclideanSpace.basisFun (Fin 3) ℝ i)) x (EuclideanSpace.basisFun (Fin 3) ℝ i) =
        peval (pderiv i (pderiv i (sphHarmPoly m a))) x := by
    intro i
    simp only [sphHarm, EuclideanSpace.basisFun_apply, fderiv_peval_single]
  simp_rw [h]
  rw [← peval_sum, ← polyLap_apply, polyLap_sphHarmPoly]
  rfl

/-- The angular test in the statements is the real compact-primitive test,
viewed as a complex-valued function. -/
theorem crossRadiusTest_eq_compactPrimitiveTest (m : ℕ) (η : ℝ → ℝ)
    (a : Fin (2 * m + 1)) (x : Phys) :
    crossRadiusTest m η a x = (compactPrimitiveTest m (sphHarm m a) η x : ℂ) := by
  simp only [crossRadiusTest, crossRadiusY, compactPrimitiveTest, compactPrimitiveY]
  rw [sphHarm_smul]
  simp only [sphHarm, div_eq_mul_inv, inv_pow]
  congr 1
  ring

/-- The complex scalar normalization in `crossRadiusMoment` agrees with the
real scalar normalization in `radialMoment`. -/
theorem GroundSequence.crossRadiusMoment_eq_radialMoment {M : NeutralMotif Λ}
    (G : GroundSequence M) (c : Phys) (m : ℕ) (η : ℝ → ℝ) (j : ℕ)
    (a : Fin (2 * m + 1)) (r : ℝ) :
    G.crossRadiusMoment c m η j a r =
      radialMoment m (sphHarm m a) η ((G.ensemble j).chartColumn c) r := by
  rw [GroundSequence.crossRadiusMoment, radialMoment]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with x
  rw [crossRadiusTest_eq_compactPrimitiveTest]
  rfl

/-- Chart columns are locally integrable: their squared norms are integrable on
every ball by the Gaussian-mass comparison. -/
theorem GroundCell.chartColumn_locallyIntegrable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c : Phys) : LocallyIntegrable (E.chartColumn c) := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Phys)
  let R' := max R 1 + 1
  have hR' : 0 < R' := by dsimp [R']; linarith [le_max_right R 1]
  have hsq : IntegrableOn (fun x => ‖E.chartColumn c x‖ ^ 2) (ball (0 : Phys) R') := by
    change IntegrableOn (fun x => E.rellichDensity
      (greenProjection (Λ.supercell l hl) (c + x))) (ball (0 : Phys) R')
    simpa only [one_mul] using (ball_mass_le_gauss E c 1 R' hR').1
  have hsqrt := (slotPairing_integral_sqrt_le measurableSet_ball measure_ball_lt_top hsq
    (fun x _ => sq_nonneg ‖E.chartColumn c x‖)).1
  have hnorm : IntegrableOn (fun x => ‖E.chartColumn c x‖) (ball (0 : Phys) R') := by
    apply hsqrt.congr
    filter_upwards [] with x
    exact Real.sqrt_sq (norm_nonneg _)
  have hmeas : AEStronglyMeasurable (E.chartColumn c) (volume.restrict (ball (0 : Phys) R')) :=
    (E.chartColumn_stronglyMeasurable c).aestronglyMeasurable.restrict
  have hint : IntegrableOn (E.chartColumn c) (ball (0 : Phys) R') :=
    (integrable_norm_iff hmeas).1 hnorm
  exact hint.mono_set
    (hR.trans (closedBall_subset_ball (by dsimp [R']; linarith [le_max_left R 1])))

/-- Derivative of a common-Hilbert angular moment from a local weak equation. -/
theorem GroundSequence.crossRadiusU_hasDerivAt_of_local {M : NeutralMotif Λ}
    (G : GroundSequence M) (c : Phys) {m : ℕ} {η : ℝ → ℝ} {r₁ r₂ R : ℝ}
    (j : ℕ) (a : Fin (2 * m + 1))
    (hη : ContDiff ℝ ∞ η) (hs : tsupport η ⊆ Icc r₁ r₂) (hr₁ : 0 < r₁)
    (T : Phys → ColumnSpace (Λ.supercell (G.size j) (G.size_pos j)) (spectators M (G.size j)))
    (hF : LocallyIntegrable ((G.ensemble j).chartColumn c))
    (hweak : ∀ Φ : Phys → ℝ, ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
      tsupport Φ ⊆ ball (0 : Phys) R → (∫ x, Δ Φ x • (G.ensemble j).chartColumn c x) =
        ∫ x, Φ x • T x)
    {r : ℝ} (hr : 0 < r) (hrr₂ : r * r₂ < R) :
    HasDerivAt (fun t => G.crossRadiusU c m η j a t)
      (lp.single 2 j (r ^ (1 - (m : ℤ)) •
        ∫ x, compactPrimitive m (sphHarm m a) η r₂ x • T (r • x))) r := by
  have hP : ContDiff ℝ ∞ (sphHarm m a) := contDiff_peval _
  have hhom : ∀ t > 0, ∀ x, sphHarm m a (t • x) = t ^ m * sphHarm m a x :=
    fun t _ x => sphHarm_smul m a t x
  have h := radialMoment_hasDerivAt_of_local hP (sphHarm_laplacian m a) hhom hη hs hr₁
    hF hweak hr hrr₂
  let L := crossRadiusSingleIsometryReal
    (fun k => ColumnSpace (Λ.supercell (G.size k) (G.size_pos k)) (spectators M (G.size k))) j
  have hmap := (L.toContinuousLinearMap.hasFDerivAt
    (x := radialMoment m (sphHarm m a) η ((G.ensemble j).chartColumn c) r)).comp_hasDerivAt r h
  convert hmap using 1 <;>
    simp only [L, crossRadiusSingleIsometryReal, GroundSequence.crossRadiusU,
      GroundSequence.crossRadiusMoment_eq_radialMoment, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometry.coe_mk, lp.lsingle_apply] <;> rfl

end ThermalCrystals.Ground
