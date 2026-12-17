import ThermalCrystals.Inputs.HarmonicSphereMean

/-!
# Radial averaging for the smooth Poisson contribution

The spherical mean-value
property is the classical input. The radial integration and translation to a
pole outside the closed support ball are proved below.
-/

open MeasureTheory Set Metric Filter InnerProductSpace
open scoped Laplacian Topology InnerProductSpace

namespace ThermalCrystals

/-- The squared Euclidean norm has constant Laplacian `6` in three dimensions. -/
theorem laplacian_norm_sq_phys (x : Phys) :
    Δ (fun z : Phys => ‖z‖ ^ 2) x = 6 := by
  let I : Phys →L[ℝ] (Phys →L[ℝ] ℝ) := innerSL ℝ (E := Phys)
  let L := I + I
  have hL : fderiv ℝ (fun z : Phys => ‖z‖ ^ 2) = L := by
    funext z
    simp [I, L, fderiv_norm_sq_apply, two_smul]
  have hb (i : Fin 3) : I (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = 1 := by
    change ⟪(EuclideanSpace.single i 1 : Phys), EuclideanSpace.single i 1⟫_ℝ = 1
    rw [real_inner_self_eq_norm_sq]
    simp
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, hL, ContinuousLinearMap.fderiv, EuclideanSpace.basisFun_apply,
    L, add_apply, hb]
  norm_num

private theorem laplacian_translate (f : Phys → ℝ) (y x : Phys) :
    Δ (fun z => f (z - y)) x = Δ f (x - y) := by
  simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDeriv_comp_sub]

private theorem integrable_mul_supported_ball {a : ℝ} {f η : Phys → ℝ}
    (hf : ContinuousOn f (closedBall 0 a)) (hη : Integrable η)
    (hzero : ∀ z ∉ closedBall 0 a, η z = 0) : Integrable (fun z => f z * η z) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Phys) a).exists_bound_of_continuousOn hf
  apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s := closedBall 0 a) ?_
    (fun z hz => by rw [hzero z hz, mul_zero])
  refine ((hη.integrableOn (s := closedBall 0 a)).norm.const_mul M).mono'
    ((hf.aestronglyMeasurable measurableSet_closedBall).mul hη.integrableOn.1) ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure Phys)) measurableSet_closedBall] with z hz
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hM z hz) (norm_nonneg _)

private theorem integral_polar_phys {G : Phys → ℝ} (hG : Integrable G) :
    (∫ z, G z) = ∫ r : Ioi (0 : ℝ),
      (∫ θ : sphere (0 : Phys) 1, G ((r : ℝ) • (θ : Phys)) ∂(volume : Measure Phys).toSphere)
      ∂Measure.volumeIoiPow 2 := by
  let σ := (volume : Measure Phys).toSphere
  let ν := Measure.volumeIoiPow 2
  let F (p : sphere (0 : Phys) 1 × Ioi (0 : ℝ)) := G ((p.2 : ℝ) • (p.1 : Phys))
  have hpunct : MeasurableSet ({0}ᶜ : Set Phys) := (measurableSet_singleton 0).compl
  let e := homeomorphUnitSphereProd Phys
  have he : MeasurePreserving e ((volume : Measure Phys).comap (↑)) (σ.prod ν) := by
    simpa [e, σ, ν] using (volume : Measure Phys).measurePreserving_homeomorphUnitSphereProd
  have hcomp (z : ({0}ᶜ : Set Phys)) : F (e z) = G (z : Phys) := by
    have hz : (z : Phys) ≠ 0 := z.2
    have hn : ‖(z : Phys)‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    simp only [F, e, homeomorphUnitSphereProd_apply_snd_coe,
      homeomorphUnitSphereProd_apply_fst_coe, smul_smul, mul_inv_cancel₀ hn, one_smul]
  have hGsub : Integrable (fun z : ({0}ᶜ : Set Phys) => G z)
      ((volume : Measure Phys).comap (↑)) := by
    exact ((measurePreserving_subtype_coe hpunct).integrable_comp_emb
      (MeasurableEmbedding.subtype_coe hpunct)).mpr hG.integrableOn
  have hF : Integrable F (σ.prod ν) := (he.integrable_comp_emb (Homeomorph.measurableEmbedding e)).mp
    (hGsub.congr (Eventually.of_forall fun z => (hcomp z).symm))
  calc
    _ = ∫ z : ({0}ᶜ : Set Phys), G z ∂((volume : Measure Phys).comap (↑)) := by
      rw [integral_subtype_comap hpunct, restrict_compl_singleton]
    _ = ∫ z : ({0}ᶜ : Set Phys), F (e z) ∂((volume : Measure Phys).comap (↑)) := by
      simp only [hcomp]
    _ = ∫ p, F p ∂(σ.prod ν) := he.integral_comp (Homeomorph.measurableEmbedding e) F
    _ = _ := integral_prod_symm F hF

private theorem integral_harmonic_mul_radial {f η : Phys → ℝ} {y : Phys} {a : ℝ}
    (hmean : HarmonicSphereMean f) (hf : HarmonicOnNhd f (closedBall y a))
    (hη : Integrable η) (hunit : (∫ z, η z) = 1)
    (hradial : ∀ z w, ‖z‖ = ‖w‖ → η z = η w)
    (hzero : ∀ z ∉ closedBall 0 a, η z = 0) :
    (∫ z, f (y + z) * η z) = f y := by
  let S := sphere (0 : Phys) 1
  let σ := (volume : Measure Phys).toSphere
  let ν := Measure.volumeIoiPow 2
  let G (z : Phys) := f (y + z) * η z
  let F (p : S × Ioi (0 : ℝ)) := G ((p.2 : ℝ) • (p.1 : Phys))
  have hadd : MapsTo (fun z : Phys => y + z) (closedBall 0 a) (closedBall y a) := by
    intro z hz
    simpa only [mem_closedBall, dist_eq_norm, add_sub_cancel_left, sub_zero] using hz
  have hG : Integrable G := integrable_mul_supported_ball
    (hf.contDiffOn.continuousOn.comp (continuous_const.add continuous_id).continuousOn hadd)
    hη hzero
  have hGpol : (∫ z, G z) = ∫ r, (∫ θ, F (θ, r) ∂σ) ∂ν := integral_polar_phys hG
  have hηpol (θ : S) (r : Ioi (0 : ℝ)) : η ((r : ℝ) • (θ : Phys)) =
      η ((r : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) := by
    apply hradial
    have hθ : ‖(θ : Phys)‖ = 1 := by simp
    simp [norm_smul, hθ]
  have hslice (r : Ioi (0 : ℝ)) :
      (∫ θ, F (θ, r) ∂σ) = ∫ θ : S, f y * η ((r : ℝ) • (θ : Phys)) ∂σ := by
    by_cases hr : (r : ℝ) ≤ a
    · have hfr : HarmonicOnNhd f (closedBall y r) := hf.mono (closedBall_subset_closedBall hr)
      simp only [F, G, hηpol, integral_mul_const]
      rw [hmean.mean y r r.2 hfr, integral_const]
      simp only [σ, smul_eq_mul, mul_assoc]
    · have hz (θ : S) : η ((r : ℝ) • (θ : Phys)) = 0 := by
        apply hzero
        have hθ : ‖(θ : Phys)‖ = 1 := by simp
        have hr₀ : 0 < (r : ℝ) := r.2
        simpa only [mem_closedBall, dist_zero_right, norm_smul, hθ, Real.norm_eq_abs,
          abs_of_pos hr₀, mul_one] using hr
      simp only [F, G, hz, mul_zero]
      rfl
  have hconst : (∫ z, f y * η z) =
      ∫ r, (∫ θ : S, f y * η ((r : ℝ) • (θ : Phys)) ∂σ) ∂ν :=
    integral_polar_phys (hη.const_mul (f y))
  change (∫ z, G z) = f y
  rw [hGpol, integral_congr_ae (Eventually.of_forall hslice), ← hconst,
    integral_const_mul, hunit, mul_one]

/-- Radial averaging adds exactly the centered second moment times `c` when the
Laplacian equals `6c` on a neighborhood of the closed support ball. -/
theorem radial_mean_constant_lap {u η : Phys → ℝ} {y : Phys} {a c : ℝ} {O : Set Phys}
    (hO : IsOpen O) (hball : closedBall y a ⊆ O)
    (hu : ContDiffOn ℝ 2 u O) (hΔ : ∀ x ∈ O, Δ u x = 6 * c)
    (hmean : HarmonicSphereMean (fun x => u x - c * ‖x - y‖ ^ 2))
    (hη : Integrable η) (hunit : (∫ z, η z) = 1)
    (hradial : ∀ z w, ‖z‖ = ‖w‖ → η z = η w)
    (hzero : ∀ z ∉ closedBall 0 a, η z = 0) :
    (∫ z, u (y + z) * η z) = u y + c * (∫ z, ‖z‖ ^ 2 * η z) := by
  let q : Phys → ℝ := c • (fun x => ‖x - y‖ ^ 2)
  let f := u - q
  have hqs : ContDiff ℝ 2 (fun x : Phys => ‖x - y‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  have hq : ContDiff ℝ 2 q := hqs.const_smul c
  have hqΔ (z : Phys) : Δ q z = 6 * c := by
    rw [laplacian_smul c hqs.contDiffAt,
      laplacian_translate (fun x : Phys => ‖x‖ ^ 2) y z, laplacian_norm_sq_phys]
    change c * 6 = 6 * c
    ring
  have hf : HarmonicOnNhd f (closedBall y a) := by
    intro x hx
    refine ⟨(hu.contDiffAt (hO.mem_nhds (hball hx))).sub hq.contDiffAt, ?_⟩
    filter_upwards [hO.mem_nhds (hball hx)] with z hz
    change Δ (u - q) z = 0
    rw [(hu.contDiffAt (hO.mem_nhds hz)).laplacian_sub hq.contDiffAt, hΔ z hz, hqΔ, sub_self]
  have hmean_f : HarmonicSphereMean f := hmean
  have hvalue := integral_harmonic_mul_radial hmean_f hf hη hunit hradial hzero
  have hmoment : Integrable (fun z => ‖z‖ ^ 2 * η z) :=
    integrable_mul_supported_ball (continuous_norm.pow 2).continuousOn hη hzero
  have hadd : MapsTo (fun z : Phys => y + z) (closedBall 0 a) (closedBall y a) := by
    intro z hz
    simpa only [mem_closedBall, dist_eq_norm, add_sub_cancel_left, sub_zero] using hz
  have hweighted : Integrable (fun z => f (y + z) * η z) := integrable_mul_supported_ball
    (hf.contDiffOn.continuousOn.comp (continuous_const.add continuous_id).continuousOn hadd)
    hη hzero
  calc
    _ = ∫ z, f (y + z) * η z + c * (‖z‖ ^ 2 * η z) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by simp [f, q, Pi.sub_apply, add_sub_cancel_left]; ring
    _ = _ := by
      rw [integral_add hweighted (hmoment.const_mul c), integral_const_mul, hvalue]
      simp [f, q, Pi.sub_apply]

end ThermalCrystals
