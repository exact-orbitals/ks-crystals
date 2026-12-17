import ThermalCrystals.Ground.HilbertSobolevJet
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Euclidean polar disintegration and test-function flux in positive dimension

The flux identity turns a one-dimensional weak radial derivative into the Cartesian derivative
against a test with arbitrary angular dependence, including in dimension one.
-/

noncomputable section
open Set Metric MeasureTheory Filter
open scoped InnerProductSpace ENNReal ContDiff Topology
namespace ThermalCrystals.Ground.DyadicAssembly

/-- Polar integration in every positive Euclidean dimension with the physical surface measure. -/
theorem integral_polar (d : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : EuclideanSpace ℝ (Fin (d+1)) → E} (hF : Integrable F) :
    ∫ x, F x = ∫ r in Ioi (0:ℝ), r^d •
      (∫ u : sphere (0:EuclideanSpace ℝ (Fin (d+1))) 1, F (r • (u:EuclideanSpace ℝ (Fin (d+1))))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).toSphere) := by
  let ν := Measure.volumeIoiPow d
  let e := homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin (d+1)))
  have hpunct : MeasurableSet ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d+1)))) := (measurableSet_singleton 0).compl
  have he : MeasurePreserving e ((volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).comap (↑)) ((volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).toSphere.prod ν) := by
    have h := (volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).measurePreserving_homeomorphUnitSphereProd
    simpa [e, ν, finrank_euclideanSpace] using h
  let G : sphere (0 : (EuclideanSpace ℝ (Fin (d+1)))) 1 × Ioi (0 : ℝ) → E := fun p => F ((p.2 : ℝ) • (p.1 : (EuclideanSpace ℝ (Fin (d+1)))))
  have hcomp (z : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d+1))))) : G (e z) = F z := by
    have hz : (z : (EuclideanSpace ℝ (Fin (d+1)))) ≠ 0 := z.2
    have hn : 0 < ‖(z : (EuclideanSpace ℝ (Fin (d+1))))‖ := norm_pos_iff.2 hz
    simp only [G, e, homeomorphUnitSphereProd_apply_snd_coe,
      homeomorphUnitSphereProd_apply_fst_coe]
    rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have hFi : Integrable (F ∘ ((↑) : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d+1)))) → (EuclideanSpace ℝ (Fin (d+1))))) ((volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).comap (↑)) :=
    (integrableOn_iff_comap_subtypeVal hpunct).1 hF.integrableOn
  have hGi : Integrable G ((volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).toSphere.prod ν) := by
    rw [← he.integrable_comp_emb (Homeomorph.measurableEmbedding e)]
    exact hFi.congr (ae_of_all _ fun z => (hcomp z).symm)
  calc ∫ x, F x
      = ∫ z : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d+1)))), F z ∂((volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).comap (↑)) := by
        rw [integral_subtype_comap hpunct (fun x => F x), restrict_compl_singleton]
    _ = ∫ z : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d+1)))), G (e z) ∂((volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).comap (↑)) := by
        simp only [hcomp]
    _ = ∫ p, G p ∂((volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).toSphere.prod ν) := he.integral_comp (Homeomorph.measurableEmbedding e) G
    _ = ∫ r : Ioi (0 : ℝ), ∫ u, G (u, r) ∂(volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).toSphere ∂ν := integral_prod_symm G hGi
    _ = _ := by
        simp only [ν, Measure.volumeIoiPow, ENNReal.ofReal, G]
        rw [integral_withDensity_eq_integral_smul, integral_subtype_comap measurableSet_Ioi
          (fun a : ℝ => Real.toNNReal (a ^ d) • (∫ u, F (a • (u : (EuclideanSpace ℝ (Fin (d+1))))) ∂(volume : Measure (EuclideanSpace ℝ (Fin (d+1)))).toSphere))]
        · refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
          rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg (le_of_lt hr) _)]
        · exact (measurable_subtype_coe.pow_const _).real_toNNReal


/-- Smooth ambient families can be integrated over a fixed sphere without working in
sphere coordinates. This includes parameter values at the centre. -/
private theorem sphere_parametric_smooth {E B : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup B]
    [NormedSpace ℝ B] [CompleteSpace B] {F : ℝ × E → B} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun r : ℝ => ∫ u : sphere (0:E) 1, F (r,(u:E)) ∂(volume : Measure E).toSphere) := by
  let S := sphere (0:E) 1
  let μ := Measure.map ((↑) : S → E) (volume : Measure E).toSphere
  have hm : μ S ≠ ⊤ := by
    rw [show μ = _ from rfl, Measure.map_apply measurable_subtype_coe (isClosed_sphere.measurableSet)]
    exact measure_ne_top _ _
  have h := ContDiff.parametric_integral (f := fun (r:ℝ) (x:E) => F (r,x))
    (isCompact_sphere (0:E) 1) (Subset.rfl) hm hF
  convert h using 1
  ext r
  rw [show μ = _ from rfl, (MeasurableEmbedding.subtype_coe (isClosed_sphere.measurableSet)).setIntegral_map]
  change _ = ∫ u : S in {u : S | u.val ∈ S}, F (r,u.val) ∂(volume : Measure E).toSphere
  rw [show {u : S | u.val ∈ S} = univ from eq_univ_of_forall fun u => u.property, setIntegral_univ]

private theorem contDiff_flux_radial_test (d : ℕ) {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η)
    (hs : tsupport η ⊆ Ioi 0) :
    ContDiff ℝ ∞ fun x : (EuclideanSpace ℝ (Fin (d+1))) => η ‖x‖ := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x = 0
  · subst x
    have h0 : (0 : ℝ) ∉ tsupport η := fun h => (lt_irrefl (0 : ℝ)) (hs h)
    have he := continuous_norm.continuousAt.preimage_mem_nhds
      ((isClosed_tsupport η).isOpen_compl.mem_nhds (show ‖(0 : (EuclideanSpace ℝ (Fin (d+1))))‖ ∈ _ by simpa using h0))
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [he] with x hx
    exact image_eq_zero_of_notMem_tsupport hx
  · exact hη.contDiffAt.comp x (contDiffAt_norm ℝ hx)

/-- The derivative of a radial test on a positive-radius ray. -/
private theorem fderiv_flux_radial_test (d : ℕ) {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η)
    (v : (EuclideanSpace ℝ (Fin (d+1)))) {r : ℝ} (hr : 0 < r) (u : sphere (0 : (EuclideanSpace ℝ (Fin (d+1)))) 1) :
    fderiv ℝ (fun x : (EuclideanSpace ℝ (Fin (d+1))) => η ‖x‖) (r • (u : (EuclideanSpace ℝ (Fin (d+1))))) v =
      deriv η r * inner ℝ v (u : (EuclideanSpace ℝ (Fin (d+1)))) := by
  let x := r • (u : (EuclideanSpace ℝ (Fin (d+1))))
  have hn : ‖x‖ = r := by simp [x, norm_smul, abs_of_pos hr]
  have hn' : 0 < ‖x‖ := hn.symm ▸ hr
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (by positivity)
  have hfun : (fun y : (EuclideanSpace ℝ (Fin (d+1))) => √(‖y‖ ^ 2)) = fun y => ‖y‖ :=
    funext fun y => Real.sqrt_sq (norm_nonneg y)
  rw [hfun] at h
  have hh := ((hη.differentiable (by simp) ‖x‖).hasDerivAt.comp_hasFDerivAt x h).fderiv
  change fderiv ℝ (η ∘ (fun z : (EuclideanSpace ℝ (Fin (d+1))) => ‖z‖)) x v = _
  rw [hh]
  simp only [smul_apply, smul_eq_mul, add_apply, innerSL_apply_apply,
    hn, Real.sqrt_sq hr.le, two_nsmul]
  rw [show x = r • (u : (EuclideanSpace ℝ (Fin (d+1)))) from rfl, real_inner_smul_left, real_inner_comm (u : (EuclideanSpace ℝ (Fin (d+1)))) v]
  field_simp
  ring

/-- Scalar integration by parts, with the second smooth function compactly supported. -/
private theorem flux_test_IBP {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] {f g : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (v : E) :
    (∫ x, f x * fderiv ℝ g x v) = -∫ x, fderiv ℝ f x v * g x := by
  have df := (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (hf.continuous_fderiv (by simp))
  have dg := (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (hg.continuous_fderiv (by simp))
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact (df.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left
  · exact (hf.continuous.mul dg).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v).mul_left
  · exact (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left
  · exact fun x _ => hf.differentiable (by simp) x
  · exact fun x _ => hg.differentiable (by simp) x

/-- The directional flux through the radius-`r` sphere in the lifted dimension. -/
def radialFluxTest (d : ℕ) (φ : (EuclideanSpace ℝ (Fin (d+1))) → ℝ) (v : (EuclideanSpace ℝ (Fin (d+1)))) (r : ℝ) : ℝ :=
  r^d * ∫ u : sphere (0:(EuclideanSpace ℝ (Fin (d+1)))) 1,
    inner ℝ v (u : (EuclideanSpace ℝ (Fin (d+1)))) * φ (r • (u : (EuclideanSpace ℝ (Fin (d+1)))))
      ∂(volume : Measure ((EuclideanSpace ℝ (Fin (d+1))))).toSphere

theorem contDiff_radialFluxTest (d : ℕ) {φ : (EuclideanSpace ℝ (Fin (d+1))) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (v : (EuclideanSpace ℝ (Fin (d+1)))) : ContDiff ℝ ∞ (radialFluxTest d φ v) := by
  apply (contDiff_id.pow _).mul
  apply sphere_parametric_smooth (F := fun p : ℝ × (EuclideanSpace ℝ (Fin (d+1))) =>
    inner ℝ v p.2 * φ (p.1 • p.2))
  exact (contDiff_const.inner ℝ contDiff_snd).mul (hφ.comp (contDiff_fst.smul contDiff_snd))

private def radialFluxD (d : ℕ) (φ : (EuclideanSpace ℝ (Fin (d+1))) → ℝ) (v : (EuclideanSpace ℝ (Fin (d+1)))) (r : ℝ) :=
  r^d * ∫ u : sphere (0:(EuclideanSpace ℝ (Fin (d+1)))) 1,
    fderiv ℝ φ (r • (u : (EuclideanSpace ℝ (Fin (d+1))))) v ∂(volume : Measure ((EuclideanSpace ℝ (Fin (d+1))))).toSphere

private theorem contDiff_radialFluxD (d : ℕ) {φ : (EuclideanSpace ℝ (Fin (d+1))) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (v : (EuclideanSpace ℝ (Fin (d+1)))) : ContDiff ℝ ∞ (radialFluxD d φ v) := by
  apply (contDiff_id.pow _).mul
  apply sphere_parametric_smooth (F := fun p : ℝ × (EuclideanSpace ℝ (Fin (d+1))) => fderiv ℝ φ (p.1 • p.2) v)
  exact ((hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).comp
    (contDiff_fst.smul contDiff_snd)

/-- Integration by parts on the full lifted Euclidean space, expressed on positive radii. -/
private theorem weak_radialFluxD (d : ℕ) {φ : (EuclideanSpace ℝ (Fin (d+1))) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (v : (EuclideanSpace ℝ (Fin (d+1)))) {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η)
    (hs : tsupport η ⊆ Ioi 0) :
    (∫ r in Ioi (0:ℝ), η r * radialFluxD d φ v r) =
      -∫ r in Ioi (0:ℝ), deriv η r * radialFluxTest d φ v r := by
  let E := (EuclideanSpace ℝ (Fin (d+1)))
  let T (x : E) := η ‖x‖
  have hT : ContDiff ℝ ∞ T := contDiff_flux_radial_test d hη hs
  have hD (f : E → ℝ) (hf : ContDiff ℝ ∞ f) : Continuous (fun x => fderiv ℝ f x v) :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (hf.continuous_fderiv (by simp))
  have hL : Integrable (fun x : E => T x * fderiv ℝ φ x v) :=
    (hT.continuous.mul (hD φ hφ)).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v).mul_left
  have hR : Integrable (fun x : E => fderiv ℝ T x v * φ x) :=
    ((hD T hT).mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have ibp := flux_test_IBP hT hφ hc v
  rw [integral_polar d hL, integral_polar d hR] at ibp
  have hn {r : ℝ} (hr : 0 < r) (u : sphere (0:E) 1) : ‖r • (u:E)‖ = r := by
    simp [norm_smul, abs_of_pos hr]
  calc (∫ r in Ioi (0:ℝ), η r * radialFluxD d φ v r) =
      ∫ r in Ioi (0:ℝ), r^d • ∫ u : sphere (0:E) 1, T (r • (u:E)) *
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
derivative. The factor is the Euclidean polar Jacobian in dimension `d+1`. -/
theorem ae_deriv_radialFluxTest (d : ℕ) {φ : (EuclideanSpace ℝ (Fin (d+1))) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (v : (EuclideanSpace ℝ (Fin (d+1)))) :
    ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), deriv (radialFluxTest d φ v) r =
      r^d * ∫ u : sphere (0:(EuclideanSpace ℝ (Fin (d+1)))) 1,
        fderiv ℝ φ (r • (u:(EuclideanSpace ℝ (Fin (d+1))))) v ∂(volume : Measure ((EuclideanSpace ℝ (Fin (d+1))))).toSphere := by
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

end ThermalCrystals.Ground.DyadicAssembly
