module

public import ThermalCrystals.Ground.PartialWaveSphereFluxBase
public import ThermalCrystals.Ground.PartialWaveRadialGradientPolar
public import ThermalCrystals.Ground.MixedSobolevPointValue

/-! # Flux of a smooth Euclidean test through concentric spheres -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground

/-- The directional flux through the radius-`r` sphere in the lifted dimension. -/
def radialFluxTest (d : ℕ) (φ : MixedSobolev.PartialWaveSpace d → ℝ) (v : MixedSobolev.PartialWaveSpace d) (r : ℝ) : ℝ :=
  r^(2*d+2) * ∫ u : sphere (0:MixedSobolev.PartialWaveSpace d) 1,
    inner ℝ v (u : MixedSobolev.PartialWaveSpace d) * φ (r • (u : MixedSobolev.PartialWaveSpace d))
      ∂(volume : Measure (MixedSobolev.PartialWaveSpace d)).toSphere

theorem contDiff_radialFluxTest (d : ℕ) {φ : MixedSobolev.PartialWaveSpace d → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (v : MixedSobolev.PartialWaveSpace d) : ContDiff ℝ ∞ (radialFluxTest d φ v) := by
  apply (contDiff_id.pow _).mul
  apply sphere_parametric_smooth (F := fun p : ℝ × MixedSobolev.PartialWaveSpace d =>
    inner ℝ v p.2 * φ (p.1 • p.2))
  exact (contDiff_const.inner ℝ contDiff_snd).mul (hφ.comp (contDiff_fst.smul contDiff_snd))

/-- The integral of the Cartesian directional derivative over the unit sphere, scaled by the radial
surface Jacobian. -/
private def radialFluxD (d : ℕ) (φ : MixedSobolev.PartialWaveSpace d → ℝ) (v : MixedSobolev.PartialWaveSpace d) (r : ℝ) :=
  r^(2*d+2) * ∫ u : sphere (0:MixedSobolev.PartialWaveSpace d) 1,
    fderiv ℝ φ (r • (u : MixedSobolev.PartialWaveSpace d)) v ∂(volume : Measure (MixedSobolev.PartialWaveSpace d)).toSphere

private theorem contDiff_radialFluxD (d : ℕ) {φ : MixedSobolev.PartialWaveSpace d → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (v : MixedSobolev.PartialWaveSpace d) : ContDiff ℝ ∞ (radialFluxD d φ v) := by
  apply (contDiff_id.pow _).mul
  apply sphere_parametric_smooth (F := fun p : ℝ × MixedSobolev.PartialWaveSpace d => fderiv ℝ φ (p.1 • p.2) v)
  exact ((hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).comp
    (contDiff_fst.smul contDiff_snd)

/-- Integration by parts on the full lifted Euclidean space, expressed on positive radii. -/
private theorem weak_radialFluxD (d : ℕ) {φ : MixedSobolev.PartialWaveSpace d → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (v : MixedSobolev.PartialWaveSpace d) {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η)
    (hs : tsupport η ⊆ Ioi 0) :
    (∫ r in Ioi (0:ℝ), η r * radialFluxD d φ v r) =
      -∫ r in Ioi (0:ℝ), deriv η r * radialFluxTest d φ v r := by
  let E := MixedSobolev.PartialWaveSpace d
  let T (x : E) := η ‖x‖
  have hT : ContDiff ℝ ∞ T := contDiff_flux_radial_test d hη hs
  have hD (f : E → ℝ) (hf : ContDiff ℝ ∞ f) : Continuous (fun x => fderiv ℝ f x v) :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (hf.continuous_fderiv (by simp))
  have hL : Integrable (fun x : E => T x * fderiv ℝ φ x v) :=
    (hT.continuous.mul (hD φ hφ)).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v).mul_left
  have hR : Integrable (fun x : E => fderiv ℝ T x v * φ x) :=
    ((hD T hT).mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have ibp := flux_test_IBP hT hφ hc v
  rw [partialWave_integral_polar d hL, partialWave_integral_polar d hR] at ibp
  have hn {r : ℝ} (hr : 0 < r) (u : sphere (0:E) 1) : ‖r • (u:E)‖ = r := by
    simp [norm_smul, abs_of_pos hr]
  calc (∫ r in Ioi (0:ℝ), η r * radialFluxD d φ v r) =
      ∫ r in Ioi (0:ℝ), r^(2*d+2) • ∫ u : sphere (0:E) 1, T (r • (u:E)) *
        fderiv ℝ φ (r • (u:E)) v ∂(volume : Measure E).toSphere := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro r hr
          simp only [radialFluxD, T, hn hr, integral_const_mul, smul_eq_mul]
          ring
    _ = _ := ibp.trans (congrArg Neg.neg (setIntegral_congr_fun measurableSet_Ioi (fun r hr => by
      have hd (u : sphere (0:E) 1) : fderiv ℝ T (r • (u:E)) v = deriv η r * inner ℝ v (u:E) :=
        fderiv_flux_radial_test d hη v hr u
      simp only [hd, radialFluxTest, smul_eq_mul,
        mul_assoc, integral_const_mul]
      ring)))

/-- Differentiating the angular flux gives the spherical integral of the directional
derivative. The factor is the Euclidean polar Jacobian in dimension `2d+3`. -/
theorem ae_deriv_radialFluxTest (d : ℕ) {φ : MixedSobolev.PartialWaveSpace d → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (v : MixedSobolev.PartialWaveSpace d) :
    ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), deriv (radialFluxTest d φ v) r =
      r^(2*d+2) * ∫ u : sphere (0:MixedSobolev.PartialWaveSpace d) 1,
        fderiv ℝ φ (r • (u:MixedSobolev.PartialWaveSpace d)) v ∂(volume : Measure (MixedSobolev.PartialWaveSpace d)).toSphere := by
  let F := radialFluxTest d φ v
  let D := radialFluxD d φ v
  have hF : ContDiff ℝ ∞ F := contDiff_radialFluxTest d hφ v
  have hD : Continuous D := (contDiff_radialFluxD d hφ v).continuous
  have hF' : Continuous (deriv F) := hF.continuous_deriv (by simp)
  have hu : LocallyIntegrableOn (fun r => deriv F r - D r) (Ioi 0) volume :=
    (hF'.sub hD).continuousOn.locallyIntegrableOn measurableSet_Ioi
  suffices he : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), deriv F r - D r = 0 by
    exact he.mono fun r eq => sub_eq_zero.mp eq
  apply (ae_restrict_iff' measurableSet_Ioi).2
  apply isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero hu
  intro η hη hcs hs
  have hi := weak_radialFluxD d hφ hc v hη hs
  have hzi {u : ℝ → ℝ} {ζ : ℝ → ℝ} (hz : tsupport ζ ⊆ Ioi 0) :
      (∫ r in Ioi (0:ℝ), ζ r * u r) = ∫ r, ζ r * u r :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hr (hz h)), zero_mul]
  change (∫ r in Ioi (0:ℝ), η r * D r) = -∫ r in Ioi (0:ℝ), deriv η r * F r at hi
  rw [hzi hs, hzi (tsupport_deriv_subset.trans hs)] at hi
  have hb := flux_test_IBP hF hη hcs (1:ℝ)
  simp only [fderiv_apply_one_eq_deriv] at hb
  have h1 : Integrable (fun r => η r * deriv F r) :=
    (hη.continuous.mul hF').integrable_of_hasCompactSupport hcs.mul_right
  have h2 : Integrable (fun r => η r * D r) :=
    (hη.continuous.mul hD).integrable_of_hasCompactSupport hcs.mul_right
  simp only [smul_eq_mul, mul_sub, integral_sub h1 h2, sub_eq_zero]
  rw [show (∫ r, η r * deriv F r) = ∫ r, deriv F r * η r by simp only [mul_comm]]
  rw [show (∫ r, deriv η r * F r) = ∫ r, F r * deriv η r by simp only [mul_comm]] at hi
  linarith

end ThermalCrystals.Ground
