import ThermalCrystals.Ground.AngularMomentum
import ThermalCrystals.Ground.RadialHardy

/-!
# The angular Hardy inequality

Weak-gradient identities in polar form for `f : ℝ³ → H` with a Hilbert weak gradient `g`
(`HasHilbertWeakGradient`, ColumnHardy):

* `integral_polar`: `∫ F = ∫₀^∞ r² ∫_{S²} F(ru) dσ dr` for integrable `F : ℝ³ → H`;
* `weak_identity_radTest`: the weak gradient tested against the fields `η(|x|) q_c(x)` with
  `η` smooth and supported in `(0, ∞)` and `q_c` polynomials.
-/

noncomputable section

open MeasureTheory Metric Set Filter Module MvPolynomial
open scoped ENNReal InnerProductSpace ContDiff

namespace ThermalCrystals.Ground

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## Polar coordinates for Bochner integrals -/

omit [InnerProductSpace ℂ H] in
/-- **Polar coordinates.** `∫ F = ∫₀^∞ r² ∫_{S²} F(ru) dσ dr` for integrable `F : ℝ³ → H`. -/
theorem integral_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : Phys → E} (hF : Integrable F) :
    ∫ x, F x = ∫ r in Ioi (0 : ℝ), r ^ 2 • (∫ u, F (r • (u : Phys)) ∂sphMeasure) := by
  let ν := Measure.volumeIoiPow 2
  let e := homeomorphUnitSphereProd Phys
  have hpunct : MeasurableSet ({0}ᶜ : Set Phys) := (measurableSet_singleton 0).compl
  have he : MeasurePreserving e ((volume : Measure Phys).comap (↑)) (sphMeasure.prod ν) := by
    have h := (volume : Measure Phys).measurePreserving_homeomorphUnitSphereProd
    simpa [e, ν, finrank_euclideanSpace] using h
  let G : sphere (0 : Phys) 1 × Ioi (0 : ℝ) → E := fun p => F ((p.2 : ℝ) • (p.1 : Phys))
  have hcomp (z : ({0}ᶜ : Set Phys)) : G (e z) = F z := by
    have hz : (z : Phys) ≠ 0 := z.2
    have hn : 0 < ‖(z : Phys)‖ := norm_pos_iff.2 hz
    simp only [G, e, homeomorphUnitSphereProd_apply_snd_coe,
      homeomorphUnitSphereProd_apply_fst_coe]
    rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have hFi : Integrable (F ∘ ((↑) : ({0}ᶜ : Set Phys) → Phys)) ((volume : Measure Phys).comap (↑)) :=
    (integrableOn_iff_comap_subtypeVal hpunct).1 hF.integrableOn
  have hGi : Integrable G (sphMeasure.prod ν) := by
    rw [← he.integrable_comp_emb (Homeomorph.measurableEmbedding e)]
    exact hFi.congr (ae_of_all _ fun z => (hcomp z).symm)
  calc ∫ x, F x
      = ∫ z : ({0}ᶜ : Set Phys), F z ∂((volume : Measure Phys).comap (↑)) := by
        rw [integral_subtype_comap hpunct (fun x => F x), restrict_compl_singleton]
    _ = ∫ z : ({0}ᶜ : Set Phys), G (e z) ∂((volume : Measure Phys).comap (↑)) := by
        simp only [hcomp]
    _ = ∫ p, G p ∂(sphMeasure.prod ν) := he.integral_comp (Homeomorph.measurableEmbedding e) G
    _ = ∫ r : Ioi (0 : ℝ), ∫ u, G (u, r) ∂sphMeasure ∂ν := integral_prod_symm G hGi
    _ = _ := by
        simp only [ν, Measure.volumeIoiPow, ENNReal.ofReal, G]
        rw [integral_withDensity_eq_integral_smul, integral_subtype_comap measurableSet_Ioi
          (fun a : ℝ => Real.toNNReal (a ^ 2) • (∫ u, F (a • (u : Phys)) ∂sphMeasure))]
        · refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
          rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg (le_of_lt hr) _)]
        · exact (measurable_subtype_coe.pow_const _).real_toNNReal

/-! ## Radial test functions -/

theorem hasFDerivAt_norm_of_ne {x : Phys} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Phys => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (by positivity)
  have e : (fun y : Phys => √(‖y‖ ^ 2)) = fun y => ‖y‖ := funext fun y => Real.sqrt_sq (norm_nonneg y)
  rw [e] at h
  refine h.congr_fderiv ?_
  rw [Real.sqrt_sq hn.le]
  ext v
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  simp
  field_simp

/-- A test function `η(|x|)` with `η` smooth and supported in `[δ, R]`, `δ > 0`, vanishes near `0`. -/
theorem radial_eq_zero_near {η : ℝ → ℝ} {δ R : ℝ} (hK : tsupport η ⊆ Icc δ R) {x : Phys}
    (hx : ‖x‖ < δ) : η ‖x‖ = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => absurd (hK h).1 (not_le.2 hx)

/-- The radial test function `η(|x|) p(x)`. -/
def radTest (η : ℝ → ℝ) (p : Poly3) (x : Phys) : ℝ := η ‖x‖ * peval p x

theorem contDiff_peval (p : Poly3) : ContDiff ℝ ∞ (peval p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have : peval (C a) = fun _ => a := funext fun x => by simp [peval]
    rw [this]
    exact contDiff_const
  | add p q hp hq =>
    have : peval (p + q) = fun x => peval p x + peval q x := funext fun x => by simp
    rw [this]
    exact hp.add hq
  | mul_X p i hp =>
    have : peval (p * X i) = fun x => peval p x * (EuclideanSpace.proj i : Phys →L[ℝ] ℝ) x :=
      funext fun x => by simp [peval]
    rw [this]
    exact hp.mul (EuclideanSpace.proj i : Phys →L[ℝ] ℝ).contDiff

theorem radial_eventually_zero {η : ℝ → ℝ} (hs : tsupport η ⊆ Ioi 0)
    (hc : HasCompactSupport η) : (fun y : Phys => η ‖y‖) =ᶠ[nhds 0] fun _ => 0 := by
  obtain ⟨δ, R, hδ, hK⟩ := exists_Icc_of_compact_Ioi hc hs
  filter_upwards [ball_mem_nhds (0 : Phys) hδ] with y hy
  exact radial_eq_zero_near hK (by simpa using hy)

theorem contDiff_radial {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hs : tsupport η ⊆ Ioi 0)
    (hc : HasCompactSupport η) : ContDiff ℝ ∞ fun y : Phys => η ‖y‖ := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x = 0
  · subst hx
    exact contDiffAt_const.congr_of_eventuallyEq (radial_eventually_zero hs hc)
  · exact hη.contDiffAt.comp x (contDiffAt_norm ℝ hx)

theorem contDiff_radTest {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hs : tsupport η ⊆ Ioi 0)
    (hc : HasCompactSupport η) (p : Poly3) : ContDiff ℝ ∞ (radTest η p) :=
  (contDiff_radial hη hs hc).mul (contDiff_peval p)

theorem hasCompactSupport_radial {η : ℝ → ℝ} (hs : tsupport η ⊆ Ioi 0)
    (hc : HasCompactSupport η) : HasCompactSupport fun y : Phys => η ‖y‖ := by
  obtain ⟨δ, R, hδ, hK⟩ := exists_Icc_of_compact_Ioi hc hs
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Phys) R) fun y hy => ?_
  have : R < ‖y‖ := by simpa using hy
  exact image_eq_zero_of_notMem_tsupport fun h => absurd (hK h).2 (not_le.2 this)

theorem hasCompactSupport_radTest {η : ℝ → ℝ} (hs : tsupport η ⊆ Ioi 0)
    (hc : HasCompactSupport η) (p : Poly3) : HasCompactSupport (radTest η p) :=
  (hasCompactSupport_radial hs hc).mul_right

theorem fderiv_radTest {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hs : tsupport η ⊆ Ioi 0)
    (hc : HasCompactSupport η) (p : Poly3) (x : Phys) (c : Fin 3) :
    fderiv ℝ (radTest η p) x (EuclideanSpace.single c 1) =
      deriv η ‖x‖ * (x c / ‖x‖) * peval p x + η ‖x‖ * peval (pderiv c p) x := by
  by_cases hx : x = 0
  · subst hx
    have h0 : radTest η p =ᶠ[nhds 0] fun _ => 0 := by
      filter_upwards [radial_eventually_zero hs hc] with y hy
      simp only [radTest] at hy ⊢
      rw [hy, zero_mul]
    rw [h0.fderiv_eq]
    have hd : deriv η 0 = 0 := by
      have h1 : η =ᶠ[nhds 0] fun _ => 0 := by
        obtain ⟨δ, R, hδ, hK⟩ := exists_Icc_of_compact_Ioi hc hs
        filter_upwards [Iio_mem_nhds hδ] with t ht
        exact image_eq_zero_of_notMem_tsupport fun h => absurd (hK h).1 (not_le.2 ht)
      rw [h1.deriv_eq]
      simp
    have he : η 0 = 0 := image_eq_zero_of_notMem_tsupport fun h => by
      have := hs h
      simp at this
    simp [hd, he]
  · have h1 : HasFDerivAt (fun y : Phys => η ‖y‖)
        (deriv η ‖x‖ • (‖x‖⁻¹ • innerSL ℝ x)) x :=
      ((hη.differentiable (by simp)) ‖x‖).hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_norm_of_ne hx)
    have h2 := h1.mul (hasFDerivAt_peval p x)
    rw [show radTest η p = (fun y : Phys => η ‖y‖) * peval p from rfl, h2.fderiv]
    simp only [ContinuousLinearMap.add_apply, smul_apply, smul_eq_mul,
      innerSL_apply_apply, EuclideanSpace.inner_single_right]
    rw [← fderiv_peval_single p x c, (hasFDerivAt_peval p x).fderiv]
    simp
    ring

end ThermalCrystals.Ground
