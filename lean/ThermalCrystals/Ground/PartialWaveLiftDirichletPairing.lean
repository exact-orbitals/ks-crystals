import ThermalCrystals.Ground.PartialWaveLiftWeak
import ThermalCrystals.Ground.PartialWaveRadialGradient

/-! # Sesquilinear Dirichlet test pairing of the actual weak partial wave -/

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal InnerProductSpace ContDiff

namespace ThermalCrystals.Ground

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem partialWave_norm_fderiv {d : ℕ} {z : PartialWaveSpace d} (hz : z ≠ 0) :
    HasFDerivAt (fun y : PartialWaveSpace d => ‖y‖) (‖z‖⁻¹ • innerSL ℝ z) z := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.sqrt (by positivity)
  have e : (fun y : PartialWaveSpace d => √(‖y‖^2)) = fun y => ‖y‖ :=
    funext fun y => Real.sqrt_sq (norm_nonneg y)
  rw [e] at h
  refine h.congr_fderiv ?_
  rw [Real.sqrt_sq hn.le]
  ext v
  simp
  field_simp

/-- The squares of the Cartesian direction coefficients sum to one off the origin. -/
theorem partialWave_direction_sq {d : ℕ} {z : PartialWaveSpace d} (hz : z ≠ 0) :
    ∑ i, (z i / ‖z‖)^2 = 1 := by
  simp only [div_pow, ← Finset.sum_div, ← EuclideanSpace.real_norm_sq_eq,
    div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))]

omit [CompleteSpace H] in
private theorem dirichlet_radial_test_pointwise (d : ℕ) (B : ℝ → H) {η : ℝ → ℝ}
    (hη : ContDiff ℝ ∞ η) {z : PartialWaveSpace d} (hz : z ≠ 0) :
    (∑ i, fderiv ℝ (fun y : PartialWaveSpace d => η ‖y‖) z (EuclideanSpace.single i 1) •
        ((z i / ‖z‖) • B ‖z‖)) = deriv η ‖z‖ • B ‖z‖ := by
  have hd := ((hη.differentiable (by simp)) ‖z‖).hasDerivAt.comp_hasFDerivAt z (partialWave_norm_fderiv hz)
  change HasFDerivAt (fun y : PartialWaveSpace d => η ‖y‖) _ z at hd
  simp only [hd.fderiv, smul_apply, innerSL_apply_apply, EuclideanSpace.inner_single_right, smul_eq_mul,
    one_mul, smul_smul]
  rw [← Finset.sum_smul]
  congr 1
  convert congrArg (deriv η ‖z‖ * ·) (partialWave_direction_sq hz) using 1
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [div_eq_mul_inv]
    ring
  · simp

omit [CompleteSpace H] in
private theorem integral_radial_test_derivative (d : ℕ) (A : ℝ → H) :
    (∫ z : PartialWaveSpace d, A ‖z‖) =
      (partialWaveArea d).toReal • ∫ r in Ioi (0:ℝ), r^(2*d+2) • A r := by
  rw [integral_fun_norm_addHaar (volume : Measure (PartialWaveSpace d)) A]
  have h : (partialWaveArea d).toReal =
      (Module.finrank ℝ (PartialWaveSpace d) : ℝ) * volume.real (ball (0 : PartialWaveSpace d) 1) := by
    exact (volume : Measure (PartialWaveSpace d)).toSphere_real_apply_univ
  rw [h, mul_smul, Nat.cast_smul_eq_nsmul ℝ]
  simp [PartialWaveSpace]

omit [CompleteSpace H] in
private theorem radial_test_coefficient (d : ℕ) (Y : Fin (2*d+1))
    {f : Phys → H} (hf : MemLp f 2 volume) {θ : ℝ → ℝ} (ht : ContDiff ℝ ∞ θ)
    (hc : HasCompactSupport θ) (hs : tsupport θ ⊆ Ioi 0) :
    IntegrableOn (fun r : ℝ => θ r • angCoeff ⟨d,Y⟩ f r) (Ioi 0) :=
  integrableOn_test_polyCoeff (isHomogeneous_sphHarmPoly d Y) hf ht hc hs

omit [CompleteSpace H] in
private theorem radial_test_scalars (d : ℕ) (a b : ℝ → H) {r : ℝ} (hr : 0 < r) (v : ℝ) :
    r^(2*d+2) • (v • partialWaveDerivative d a b r) =
      (r^(d+2) * v) • b r - (r^(d+2) * ((d:ℝ)*v/r)) • a r := by
  have hp : r^(2*d+2) = r^(d+2)*r^d := by rw [←pow_add]; congr 1; omega
  simp only [partialWaveDerivative, smul_sub, smul_smul, hp, inv_pow]
  have h₁ : r^(d+2)*r^d * (v * (r^d)⁻¹) = r^(d+2)*v := by field_simp
  have h₂ : r^(d+2)*r^d * (v * ((r^d)⁻¹ * ((d:ℝ)/r))) = r^(d+2)*((d:ℝ)*v/r) := by
    field_simp
  rw [h₁,h₂]

/-- The vector test identity before taking the Hilbert product: both sides use
Cartesian derivatives in their respective Euclidean dimensions. -/
theorem partialWave_dirichlet_test (d : ℕ) (Y : Fin (2*d+1))
    {f : Phys → H} {g : Fin 3 → Phys → H} (hf : MemLp f 2 volume)
    (hg : ∀ i, MemLp (g i) 2 volume) (hw : HasHilbertWeakGradient f g)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (hs : tsupport η ⊆ Ioi 0) :
    (∫ z : PartialWaveSpace d, ∑ i,
      fderiv ℝ (fun y : PartialWaveSpace d => η ‖y‖) z (EuclideanSpace.single i 1) •
        ((z i / ‖z‖) • partialWaveDerivative d (angCoeff ⟨d,Y⟩ f)
          (angCoeff ⟨d,Y⟩ (radialGradientField g)) ‖z‖)) =
      (partialWaveArea d).toReal • ∫ x : Phys, ∑ i,
        fderiv ℝ (radTest η (sphHarmPoly d Y)) x (EuclideanSpace.single i 1) • g i x := by
  let a := angCoeff ⟨d,Y⟩ f
  let b := angCoeff ⟨d,Y⟩ (radialGradientField g)
  let B := partialWaveDerivative d a b
  have he : ContDiff ℝ ∞ (deriv η) := (contDiff_infty_iff_deriv.mp hη).2
  have hse : tsupport (deriv η) ⊆ Ioi 0 := tsupport_deriv_subset.trans hs
  have h₁ : IntegrableOn (fun r : ℝ => (r^(d+2) * deriv η r) • b r) (Ioi 0) :=
    radial_test_coefficient d Y (θ := fun r : ℝ => r^(d+2) * deriv η r) (radialGradientField_memLp hg)
      ((contDiff_id.pow _).mul he) hc.deriv.mul_left (tsupport_mul_subset_right.trans hse)
  have h₂s : IntegrableOn (fun r : ℝ => ((d:ℝ) * r^(d+1) * deriv η r) • a r) (Ioi 0) :=
    radial_test_coefficient d Y (θ := fun r : ℝ => (d:ℝ)*r^(d+1)*deriv η r) hf ((contDiff_const.mul (contDiff_id.pow _)).mul he)
      hc.deriv.mul_left (tsupport_mul_subset_right.trans hse)
  have h₂ : IntegrableOn (fun r : ℝ => (r^(d+2) * ((d:ℝ) * deriv η r / r)) • a r) (Ioi 0) := by
    apply h₂s.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    apply congrArg (fun c : ℝ => c • a r)
    rw [show r^(d+2) = r^(d+1)*r by rw [←pow_succ]]
    field_simp
  calc
    _ = ∫ z : PartialWaveSpace d, deriv η ‖z‖ • B ‖z‖ := by
      exact integral_congr_ae ((volume.ae_ne 0).mono fun z hz => dirichlet_radial_test_pointwise d B hη hz)
    _ = (partialWaveArea d).toReal • ∫ r in Ioi (0:ℝ), r^(2*d+2) • (deriv η r • B r) :=
      integral_radial_test_derivative d (fun r => deriv η r • B r)
    _ = (partialWaveArea d).toReal • ((∫ r in Ioi (0:ℝ), (r^(d+2)*deriv η r) • b r) -
        ∫ r in Ioi (0:ℝ), (r^(d+2)*((d:ℝ)*deriv η r / r)) • a r) := by
      rw [← integral_sub h₁ h₂]
      apply congrArg (fun c : H => (partialWaveArea d).toReal • c)
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r (hr : 0 < r)
      dsimp only
      exact radial_test_scalars d a b hr (deriv η r)
    _ = _ := congrArg (fun c : H => (partialWaveArea d).toReal • c)
      (partialWave_weak_dirichlet_polar d Y hf hg hw hη hc hs).symm

end ThermalCrystals.Ground
