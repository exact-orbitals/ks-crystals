import ThermalCrystals.Ground.TransportContactKernel

/-!
# The coefficient law and its radial marginal (S3b.6a–d)

The six transport fields are averaged over a coefficient vector `a : Coeff = ℝ⁶` drawn from a
smooth radial probability density `ζ` supported in the open unit ball (`CoeffSmear`). For every
point `x` the lead `a ↦ Z_a(x)` is a coisometry, and its law is the three-dimensional marginal
`ν = radialLaw ζ` of `ζ` on the cosine block.

Definitions: `CoeffSmear`, `coeffMeasure`, `coeffJoin`,
`radialLaw`, `smearScale`, `referenceMap`. The contact kernel is in `TransportContactKernel`.

Main statements:

* `coeffJoinEquiv`: `coeffJoin` as a linear isometry equivalence
  `WithLp 2 (Phys × Phys) ≃ₗᵢ[ℝ] Coeff`; `norm_coeffJoin_sq`, `integral_coeffJoin`.
* `radialLaw_greenSmear` (S3b.6a): `ν` is a `GreenSmear 1`.
* `lead_law` (S3b.6b): for every centre, wavelength and point, the push-forward of the
  coefficient measure under `a ↦ Z_a(x)` is `ν(z) dz`.
* `radialLaw_secondMoment` (S3b.6c): `m₂(ν) = m₂(ζ)/2`.
* `smearScale_greenSmear` (S3b.6d): the rescaling `η_s(y) = s⁻³ η(y/s)` of a `GreenSmear b` is a
  `GreenSmear (s b)` with second moment `s² m₂(η)`.
* `exists_coeffSmear`: a coefficient law exists.

Route. For angles `u : Fin 3 → ℝ` let `R_u(z, w)` be the coefficient vector whose `i`-th plane
`((i, 0), (i, 1))` holds `(z_i, w_i)` rotated by `u_i`. It is a linear isometry
`WithLp 2 (Phys × Phys) → Coeff` between spaces of dimension six, hence a linear isometry
equivalence, hence volume preserving (`LinearIsometryEquiv.measurePreserving`,
`WithLp.volume_preserving_symm_measurableEquiv_toLp_prod`). For `u = 0` it is `coeffJoin`. With
`u_i = (x_(i+1) - c_(i+1))/ℓ`, the lead of `R_u(z, w)` at `x` is `z`, and `ζ ∘ R_u = ζ ∘ coeffJoin`
because `ζ` is radial; Tonelli then gives the lead law. Smoothness of `ν` is
`ContDiff.parametric_integral` over the closed unit ball, where the integrand lives.
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal ContDiff

namespace ThermalCrystals.Ground

namespace Transport

/-! ## Definitions -/

/-- A coefficient law: a smooth radial probability density on `Coeff` supported in the open
unit ball. -/
structure CoeffSmear (ζ : Coeff → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ζ
  radial : ∀ a b : Coeff, ‖a‖ = ‖b‖ → ζ a = ζ b
  nonneg : ∀ a, 0 ≤ ζ a
  support_ball : Function.support ζ ⊆ ball (0 : Coeff) 1
  integrable : Integrable ζ volume
  mass_one : ∫ a, ζ a = 1

/-- The coefficient measure `ζ(a) da` on `Coeff`. -/
def coeffMeasure (ζ : Coeff → ℝ) : Measure Coeff :=
  volume.withDensity fun a => ENNReal.ofReal (ζ a)

/-- The coefficient vector with cosine block `z` and sine block `w`. -/
def coeffJoin (z w : Phys) : Coeff :=
  WithLp.toLp 2 fun p : Fin 3 × Fin 2 => ![z p.1, w p.1] p.2

/-- The radial law `ν = radialLaw ζ`: the marginal of `ζ` on the cosine block. -/
def radialLaw (ζ : Coeff → ℝ) (z : Phys) : ℝ := ∫ w : Phys, ζ (coeffJoin z w)

/-- The rescaled density `η_s(y) = s⁻³ η(y/s)`. -/
def smearScale (s : ℝ) (η : Phys → ℝ) (y : Phys) : ℝ := (s ^ 3)⁻¹ * η (s⁻¹ • y)

/-- The reference map `T_{a,t}(x) = x + t χ_D(x) Z_a(x)` of (C7). -/
def referenceMap (c : Phys) (D ℓ t : ℝ) (a : Coeff) (x : Phys) : Phys :=
  x + (t * cutoffAt c D x) • lead c ℓ a x

/-! ## Rotated joins of two blocks -/

/-- The coefficient vector whose plane `((i, 0), (i, 1))` holds `(z_i, w_i)` rotated by the
angle `u_i`. For `u = 0` it is `coeffJoin z w`. -/
private def rotJoin (u : Fin 3 → ℝ) (z w : Phys) : Coeff :=
  WithLp.toLp 2 fun p : Fin 3 × Fin 2 =>
    ![z p.1 * Real.cos (u p.1) - w p.1 * Real.sin (u p.1),
      z p.1 * Real.sin (u p.1) + w p.1 * Real.cos (u p.1)] p.2

private theorem rotJoin_apply_zero (u : Fin 3 → ℝ) (z w : Phys) (i : Fin 3) :
    rotJoin u z w (i, 0) = z i * Real.cos (u i) - w i * Real.sin (u i) := rfl

private theorem rotJoin_apply_one (u : Fin 3 → ℝ) (z w : Phys) (i : Fin 3) :
    rotJoin u z w (i, 1) = z i * Real.sin (u i) + w i * Real.cos (u i) := rfl

private theorem rotJoin_zero (z w : Phys) : rotJoin 0 z w = coeffJoin z w := by
  ext ⟨i, k⟩
  fin_cases k <;> simp [rotJoin, coeffJoin]

private theorem norm_rotJoin_sq (u : Fin 3 → ℝ) (z w : Phys) :
    ‖rotJoin u z w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_two, rotJoin_apply_zero, rotJoin_apply_one]
  simp only [Real.norm_eq_abs, sq_abs]
  linear_combination (z i ^ 2 + w i ^ 2) * Real.sin_sq_add_cos_sq (u i)

/-- `rotJoin u` as a linear map on the `ℓ²` product. -/
private def rotJoinₗ (u : Fin 3 → ℝ) : WithLp 2 (Phys × Phys) →ₗ[ℝ] Coeff where
  toFun p := rotJoin u p.fst p.snd
  map_add' p q := by
    ext ⟨i, k⟩
    fin_cases k <;> simp [rotJoin] <;> ring
  map_smul' r p := by
    ext ⟨i, k⟩
    fin_cases k <;> simp [rotJoin] <;> ring

private theorem finrank_prod_eq_finrank_coeff :
    Module.finrank ℝ (WithLp 2 (Phys × Phys)) = Module.finrank ℝ Coeff := by
  rw [(WithLp.linearEquiv 2 ℝ (Phys × Phys)).finrank_eq, Module.finrank_prod,
    finrank_euclideanSpace, finrank_euclideanSpace]
  simp

/-- `rotJoin u` as a linear isometry equivalence. -/
private def rotJoinEquiv (u : Fin 3 → ℝ) : WithLp 2 (Phys × Phys) ≃ₗᵢ[ℝ] Coeff :=
  LinearIsometry.toLinearIsometryEquiv
    { rotJoinₗ u with
      norm_map' := fun p => by
        have h := norm_rotJoin_sq u p.fst p.snd
        rw [← WithLp.prod_norm_sq_eq_of_L2] at h
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h }
    finrank_prod_eq_finrank_coeff

/-- `rotJoin u` as a measurable equivalence of `Phys × Phys` with `Coeff`. -/
private def rotJoinMeas (u : Fin 3 → ℝ) : (Phys × Phys) ≃ᵐ Coeff :=
  (MeasurableEquiv.toLp 2 (Phys × Phys)).trans (rotJoinEquiv u).toMeasurableEquiv

private theorem rotJoinMeas_apply (u : Fin 3 → ℝ) (p : Phys × Phys) :
    rotJoinMeas u p = rotJoin u p.1 p.2 := rfl

private theorem rotJoinMeas_measurePreserving (u : Fin 3 → ℝ) :
    MeasurePreserving (rotJoinMeas u) (volume : Measure (Phys × Phys)) (volume : Measure Coeff) :=
  (rotJoinEquiv u).measurePreserving.comp
    (MeasurePreserving.symm _ (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod Phys Phys))

/-! ## `coeffJoin` is a linear isometry equivalence -/

/-- `coeffJoin` as a linear isometry equivalence of the `ℓ²` product of two copies of physical
space with the coefficient space. -/
def coeffJoinEquiv : WithLp 2 (Phys × Phys) ≃ₗᵢ[ℝ] Coeff := rotJoinEquiv 0

theorem coeffJoinEquiv_apply (p : WithLp 2 (Phys × Phys)) :
    coeffJoinEquiv p = coeffJoin p.fst p.snd :=
  rotJoin_zero _ _

/-- `coeffJoin` is isometric for the `ℓ²` combination of its blocks. -/
theorem norm_coeffJoin_sq (z w : Phys) : ‖coeffJoin z w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 := by
  rw [← rotJoin_zero]
  exact norm_rotJoin_sq 0 z w

theorem norm_le_norm_coeffJoin_left (z w : Phys) : ‖z‖ ≤ ‖coeffJoin z w‖ := by
  have h := norm_coeffJoin_sq z w
  nlinarith [norm_nonneg z, norm_nonneg w, norm_nonneg (coeffJoin z w)]

theorem norm_le_norm_coeffJoin_right (z w : Phys) : ‖w‖ ≤ ‖coeffJoin z w‖ := by
  have h := norm_coeffJoin_sq z w
  nlinarith [norm_nonneg z, norm_nonneg w, norm_nonneg (coeffJoin z w)]

/-- Exchanging the two blocks keeps the norm. -/
theorem norm_coeffJoin_swap (z w : Phys) : ‖coeffJoin w z‖ = ‖coeffJoin z w‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_coeffJoin_sq, norm_coeffJoin_sq,
    add_comm]

theorem contDiff_coeffJoin : ContDiff ℝ ∞ fun p : Phys × Phys => coeffJoin p.1 p.2 := by
  have h : (fun p : Phys × Phys => coeffJoin p.1 p.2) =
      fun p => coeffJoinEquiv (WithLp.toLp 2 p) :=
    funext fun p => (coeffJoinEquiv_apply _).symm
  rw [h]
  exact coeffJoinEquiv.contDiff.comp WithLp.contDiff_toLp

theorem continuous_coeffJoin : Continuous fun p : Phys × Phys => coeffJoin p.1 p.2 :=
  contDiff_coeffJoin.continuous

/-- The map `(z, w) ↦ coeffJoin z w` preserves volume. -/
theorem measurePreserving_coeffJoin :
    MeasurePreserving (fun p : Phys × Phys => coeffJoin p.1 p.2) volume volume := by
  have h : (fun p : Phys × Phys => coeffJoin p.1 p.2) = rotJoinMeas 0 :=
    funext fun p => (rotJoin_zero p.1 p.2).symm
  rw [h]
  exact rotJoinMeas_measurePreserving 0

theorem measurableEmbedding_coeffJoin :
    MeasurableEmbedding fun p : Phys × Phys => coeffJoin p.1 p.2 := by
  have h : (fun p : Phys × Phys => coeffJoin p.1 p.2) = rotJoinMeas 0 :=
    funext fun p => (rotJoin_zero p.1 p.2).symm
  rw [h]
  exact (rotJoinMeas 0).measurableEmbedding

/-- Change of variables `a = coeffJoin z w` for the Bochner integral. -/
theorem integral_coeffJoin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Coeff → E) : ∫ p : Phys × Phys, g (coeffJoin p.1 p.2) = ∫ a, g a :=
  measurePreserving_coeffJoin.integral_comp measurableEmbedding_coeffJoin g

/-- The lead at `x` of the rotated join with the angles of `x` is the first block. -/
private theorem lead_rotJoin (c : Phys) (ℓ : ℝ) (x z w : Phys) :
    lead c ℓ (rotJoin (fun i => ℓ⁻¹ * (x (i + 1) - c (i + 1))) z w) x = z := by
  ext i
  rw [lead_apply, rotJoin_apply_zero, rotJoin_apply_one, trig]
  linear_combination z i * Real.sin_sq_add_cos_sq (ℓ⁻¹ * (x (i + 1) - c (i + 1)))

/-! ## Elementary properties of a coefficient law -/

namespace CoeffSmear

variable {ζ : Coeff → ℝ}

theorem continuous (hζ : CoeffSmear ζ) : Continuous ζ := hζ.smooth.continuous

theorem eq_zero (hζ : CoeffSmear ζ) {a : Coeff} (ha : 1 ≤ ‖a‖) : ζ a = 0 := by
  by_contra h
  have h' := hζ.support_ball h
  rw [mem_ball, dist_zero_right] at h'
  linarith

theorem apply_coeffJoin_swap (hζ : CoeffSmear ζ) (z w : Phys) :
    ζ (coeffJoin w z) = ζ (coeffJoin z w) :=
  hζ.radial _ _ (norm_coeffJoin_swap z w)

/-- The integrand of `radialLaw` vanishes unless both blocks lie in the open unit ball. -/
theorem apply_coeffJoin_eq_zero (hζ : CoeffSmear ζ) {z w : Phys} (h : 1 ≤ ‖z‖ ∨ 1 ≤ ‖w‖) :
    ζ (coeffJoin z w) = 0 := by
  refine hζ.eq_zero ?_
  rcases h with h | h
  · exact h.trans (norm_le_norm_coeffJoin_left z w)
  · exact h.trans (norm_le_norm_coeffJoin_right z w)

end CoeffSmear

private theorem coeffSmear_rotJoin {ζ : Coeff → ℝ} (hζ : CoeffSmear ζ) (u : Fin 3 → ℝ)
    (z w : Phys) : ζ (rotJoin u z w) = ζ (coeffJoin z w) :=
  hζ.radial _ _ (by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_rotJoin_sq, norm_coeffJoin_sq])

/-- The slices of a coefficient law are integrable. -/
theorem coeffSmear_integrable_slice {ζ : Coeff → ℝ} (hζ : CoeffSmear ζ) (z : Phys) :
    Integrable fun w : Phys => ζ (coeffJoin z w) := by
  refine (hζ.continuous.comp (continuous_coeffJoin.comp
    (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Phys) 1) fun w hw => ?_
  rw [mem_closedBall, dist_zero_right, not_le] at hw
  exact hζ.apply_coeffJoin_eq_zero (Or.inr hw.le)

/-- A continuous weight times a coefficient law, read in the two blocks, is integrable. -/
theorem coeffSmear_integrable_mul {ζ : Coeff → ℝ} (hζ : CoeffSmear ζ) {g : Phys × Phys → ℝ}
    (hg : Continuous g) :
    Integrable fun p : Phys × Phys => g p * ζ (coeffJoin p.1 p.2) := by
  refine (hg.mul (hζ.continuous.comp continuous_coeffJoin)).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Phys × Phys) 1) fun p hp => ?_
  rw [mem_closedBall, dist_zero_right, not_le, Prod.norm_def, lt_max_iff] at hp
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [hζ.apply_coeffJoin_eq_zero (hp.imp le_of_lt le_of_lt), mul_zero]

/-- The coefficient measure of a coefficient law is a probability measure. -/
theorem coeffMeasure_isProbability {ζ : Coeff → ℝ} (h : CoeffSmear ζ) :
    IsProbabilityMeasure (coeffMeasure ζ) := by
  constructor
  rw [coeffMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal h.integrable (ae_of_all _ h.nonneg), h.mass_one,
    ENNReal.ofReal_one]

/-- Almost every coefficient vector has norm below one, so `field_localFlow` and `flow_bounds`
apply to the coefficient average. -/
theorem coeffMeasure_ae_norm_lt {ζ : Coeff → ℝ} (h : CoeffSmear ζ) :
    ∀ᵐ a ∂coeffMeasure ζ, ‖a‖ < 1 := by
  rw [coeffMeasure, ae_withDensity_iff h.smooth.continuous.measurable.ennreal_ofReal]
  refine ae_of_all _ fun a ha => ?_
  have hpos : ζ a ≠ 0 := fun h0 => ha (by rw [h0, ENNReal.ofReal_zero])
  simpa [mem_ball, dist_zero_right] using h.support_ball hpos

/-! ## S3b.6a: the radial law is a `GreenSmear 1` -/

/-- `ν(z) = ∫ ζ(coeffJoin z w) dw` as a set integral over the closed unit ball, where the
integrand lives. -/
theorem radialLaw_eq_setIntegral {ζ : Coeff → ℝ} (hζ : CoeffSmear ζ) (z : Phys) :
    radialLaw ζ z = ∫ w in closedBall (0 : Phys) 1, ζ (coeffJoin z w) := by
  rw [radialLaw, setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro w hw
  rw [mem_closedBall, dist_zero_right, not_le] at hw
  exact hζ.apply_coeffJoin_eq_zero (Or.inr hw.le)

theorem radialLaw_contDiff {ζ : Coeff → ℝ} (hζ : CoeffSmear ζ) : ContDiff ℝ ∞ (radialLaw ζ) := by
  have h : radialLaw ζ = fun z => ∫ w in closedBall (0 : Phys) 1, ζ (coeffJoin z w) :=
    funext (radialLaw_eq_setIntegral hζ)
  rw [h]
  exact ContDiff.parametric_integral (isCompact_closedBall 0 1) subset_rfl
    measure_closedBall_lt_top.ne (hζ.smooth.comp contDiff_coeffJoin)

theorem radialLaw_radial {ζ : Coeff → ℝ} (hζ : CoeffSmear ζ) (z z' : Phys) (h : ‖z‖ = ‖z'‖) :
    radialLaw ζ z = radialLaw ζ z' := by
  refine integral_congr_ae (ae_of_all _ fun w => hζ.radial _ _ ?_)
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_coeffJoin_sq, norm_coeffJoin_sq, h]

theorem radialLaw_nonneg {ζ : Coeff → ℝ} (hζ : CoeffSmear ζ) (z : Phys) : 0 ≤ radialLaw ζ z :=
  integral_nonneg fun _ => hζ.nonneg _

theorem radialLaw_eq_zero {ζ : Coeff → ℝ} (hζ : CoeffSmear ζ) {z : Phys} (hz : 1 ≤ ‖z‖) :
    radialLaw ζ z = 0 := by
  rw [radialLaw]
  simp only [hζ.apply_coeffJoin_eq_zero (Or.inl hz), integral_zero]

theorem radialLaw_support {ζ : Coeff → ℝ} (hζ : CoeffSmear ζ) :
    Function.support (radialLaw ζ) ⊆ ball (0 : Phys) 1 := by
  intro z hz
  rw [mem_ball, dist_zero_right]
  by_contra h
  exact hz (radialLaw_eq_zero hζ (not_lt.1 h))

theorem radialLaw_hasCompactSupport {ζ : Coeff → ℝ} (hζ : CoeffSmear ζ) :
    HasCompactSupport (radialLaw ζ) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1)
    ((radialLaw_support hζ).trans ball_subset_closedBall)

theorem radialLaw_integrable {ζ : Coeff → ℝ} (hζ : CoeffSmear ζ) :
    Integrable (radialLaw ζ) volume :=
  (radialLaw_contDiff hζ).continuous.integrable_of_hasCompactSupport
    (radialLaw_hasCompactSupport hζ)

/-- Fubini for the radial law: `∫ g(z) ν(z) dz = ∫ g(z) ζ(coeffJoin z w) d(z, w)`. -/
theorem integral_mul_radialLaw {ζ : Coeff → ℝ} (hζ : CoeffSmear ζ) {g : Phys → ℝ}
    (hg : Continuous g) :
    ∫ z, g z * radialLaw ζ z = ∫ p : Phys × Phys, g p.1 * ζ (coeffJoin p.1 p.2) := by
  rw [Measure.volume_eq_prod,
    integral_prod _ (coeffSmear_integrable_mul hζ (g := fun p : Phys × Phys => g p.1)
      (hg.comp continuous_fst))]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [radialLaw, ← integral_const_mul]

theorem radialLaw_mass_one {ζ : Coeff → ℝ} (hζ : CoeffSmear ζ) : ∫ z, radialLaw ζ z = 1 := by
  have h := integral_mul_radialLaw hζ (g := fun _ => (1 : ℝ)) continuous_const
  simp only [one_mul] at h
  rw [h, integral_coeffJoin (fun a => ζ a), hζ.mass_one]

/-- **S3b.6a.** The marginal of a coefficient law is a `GreenSmear` of radius one. -/
theorem radialLaw_greenSmear (ζ : Coeff → ℝ) (hζ : CoeffSmear ζ) : GreenSmear 1 (radialLaw ζ) where
  radius_pos := one_pos
  smooth := radialLaw_contDiff hζ
  radial := radialLaw_radial hζ
  nonneg := radialLaw_nonneg hζ
  support_ball := radialLaw_support hζ
  integrable := radialLaw_integrable hζ
  mass_one := radialLaw_mass_one hζ

/-! ## S3b.6b: the lead has the radial law at every point -/

/-- **S3b.6b.** For every centre, wavelength and point, the push-forward of the coefficient
measure under `a ↦ Z_a(x)` is `ν(z) dz`. -/
theorem lead_law (ζ : Coeff → ℝ) (hζ : CoeffSmear ζ) (c : Phys) (ℓ : ℝ) (x : Phys) :
    (coeffMeasure ζ).map (fun a => lead c ℓ a x) =
      volume.withDensity fun z => ENNReal.ofReal (radialLaw ζ z) := by
  set u : Fin 3 → ℝ := fun i => ℓ⁻¹ * (x (i + 1) - c (i + 1)) with hu
  have hL : Measurable fun a : Coeff => lead c ℓ a x := (leadL c ℓ x).continuous.measurable
  have hζm : Measurable fun a : Coeff => ENNReal.ofReal (ζ a) :=
    hζ.continuous.measurable.ennreal_ofReal
  ext A hA
  have hLA : MeasurableSet ((fun a : Coeff => lead c ℓ a x) ⁻¹' A) := hL hA
  have hF : Measurable fun p : Phys × Phys =>
      ((fun a : Coeff => lead c ℓ a x) ⁻¹' A).indicator (fun a => ENNReal.ofReal (ζ a))
        (rotJoinMeas u p) :=
    (hζm.indicator hLA).comp (rotJoinMeas u).measurable
  rw [Measure.map_apply hL hA, coeffMeasure, withDensity_apply _ hLA, withDensity_apply _ hA,
    ← lintegral_indicator hLA, ← lintegral_indicator hA,
    ← (rotJoinMeas_measurePreserving u).lintegral_comp_emb (rotJoinMeas u).measurableEmbedding,
    Measure.volume_eq_prod, lintegral_prod _ hF.aemeasurable]
  refine lintegral_congr fun z => ?_
  by_cases hz : z ∈ A
  · rw [indicator_of_mem hz, radialLaw,
      ofReal_integral_eq_lintegral_ofReal (coeffSmear_integrable_slice hζ z)
        (ae_of_all _ fun w => hζ.nonneg _)]
    refine lintegral_congr fun w => ?_
    have hmem : rotJoinMeas u (z, w) ∈ (fun a : Coeff => lead c ℓ a x) ⁻¹' A := by
      rw [mem_preimage, rotJoinMeas_apply, hu, lead_rotJoin]
      exact hz
    rw [indicator_of_mem hmem, rotJoinMeas_apply, coeffSmear_rotJoin hζ]
  · rw [indicator_of_notMem hz]
    have hzero : ∀ w : Phys, ((fun a : Coeff => lead c ℓ a x) ⁻¹' A).indicator
        (fun a => ENNReal.ofReal (ζ a)) (rotJoinMeas u (z, w)) = 0 := fun w => by
      refine indicator_of_notMem ?_ _
      rw [mem_preimage, rotJoinMeas_apply, hu, lead_rotJoin]
      exact hz
    simp only [hzero, lintegral_zero]

/-- The coefficient average of a function of the lead at `x` is its `ν`-average (Lebesgue
integral form of `lead_law`). -/
theorem lintegral_lead_coeffMeasure (ζ : Coeff → ℝ) (hζ : CoeffSmear ζ) (c : Phys) (ℓ : ℝ)
    (x : Phys) {f : Phys → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ a, f (lead c ℓ a x) ∂coeffMeasure ζ = ∫⁻ z, ENNReal.ofReal (radialLaw ζ z) * f z := by
  have hL : Measurable fun a : Coeff => lead c ℓ a x := (leadL c ℓ x).continuous.measurable
  rw [← lintegral_map hf hL, lead_law ζ hζ c ℓ x,
    lintegral_withDensity_eq_lintegral_mul _
      (radialLaw_contDiff hζ).continuous.measurable.ennreal_ofReal hf]
  rfl

/-- The coefficient average of a function of the lead at `x` is its `ν`-average (Bochner
integral form of `lead_law`). -/
theorem integral_lead_coeffMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ζ : Coeff → ℝ) (hζ : CoeffSmear ζ) (c : Phys) (ℓ : ℝ) (x : Phys) {f : Phys → E}
    (hf : AEStronglyMeasurable f volume) :
    ∫ a, f (lead c ℓ a x) ∂coeffMeasure ζ = ∫ z, radialLaw ζ z • f z := by
  have hfm : AEStronglyMeasurable f ((coeffMeasure ζ).map fun a => lead c ℓ a x) := by
    rw [lead_law ζ hζ c ℓ x]
    exact hf.mono_ac (withDensity_absolutelyContinuous _ _)
  have hL : Measurable fun a : Coeff => lead c ℓ a x := (leadL c ℓ x).continuous.measurable
  rw [← integral_map hL.aemeasurable hfm, lead_law ζ hζ c ℓ x,
    integral_withDensity_eq_integral_toReal_smul
      (radialLaw_contDiff hζ).continuous.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [ENNReal.toReal_ofReal (radialLaw_nonneg hζ z)]

/-! ## S3b.6c: the second moment of the radial law -/

/-- **S3b.6c.** `m₂(ν) = m₂(ζ)/2`: the cosine and sine blocks of a radial law carry the same
second moment, and together they carry all of it. -/
theorem radialLaw_secondMoment (ζ : Coeff → ℝ) (hζ : CoeffSmear ζ) :
    smearSecondMoment (radialLaw ζ) = (∫ a, ‖a‖ ^ 2 * ζ a) / 2 := by
  have hfst : smearSecondMoment (radialLaw ζ) =
      ∫ p : Phys × Phys, ‖p.1‖ ^ 2 * ζ (coeffJoin p.1 p.2) :=
    integral_mul_radialLaw hζ (g := fun z => ‖z‖ ^ 2) (continuous_norm.pow 2)
  have hswap : ∫ p : Phys × Phys, ‖p.2‖ ^ 2 * ζ (coeffJoin p.1 p.2) =
      ∫ p : Phys × Phys, ‖p.1‖ ^ 2 * ζ (coeffJoin p.1 p.2) := by
    rw [Measure.volume_eq_prod, ← integral_prod_swap]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [Prod.fst_swap, Prod.snd_swap, hζ.apply_coeffJoin_swap]
  have htot : ∫ a, ‖a‖ ^ 2 * ζ a =
      (∫ p : Phys × Phys, ‖p.1‖ ^ 2 * ζ (coeffJoin p.1 p.2)) +
        ∫ p : Phys × Phys, ‖p.2‖ ^ 2 * ζ (coeffJoin p.1 p.2) := by
    rw [← integral_coeffJoin (fun a => ‖a‖ ^ 2 * ζ a),
      ← integral_add (coeffSmear_integrable_mul hζ (g := fun p : Phys × Phys => ‖p.1‖ ^ 2)
        (by fun_prop)) (coeffSmear_integrable_mul hζ (g := fun p : Phys × Phys => ‖p.2‖ ^ 2)
        (by fun_prop))]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [norm_coeffJoin_sq]
    ring
  rw [hfst, htot, hswap]
  ring

/-! ## S3b.6d: rescaling a `GreenSmear` -/

private theorem integral_comp_inv_smul_phys {s : ℝ} (hs : 0 < s) (f : Phys → ℝ) :
    ∫ y : Phys, f (s⁻¹ • y) = s ^ 3 * ∫ y, f y := by
  rw [Measure.integral_comp_inv_smul_of_nonneg volume f hs.le, finrank_euclideanSpace_fin,
    smul_eq_mul]

/-- **S3b.6d.** Rescaling a `GreenSmear`: radius and second moment scale by `s` and `s²`. -/
theorem smearScale_greenSmear (b : ℝ) (η : Phys → ℝ) (hη : GreenSmear b η) (s : ℝ)
    (hs : 0 < s) :
    GreenSmear (s * b) (smearScale s η) ∧
      smearSecondMoment (smearScale s η) = s ^ 2 * smearSecondMoment η := by
  have hs3 : s ^ 3 ≠ 0 := pow_ne_zero 3 hs.ne'
  have hnorm : ∀ y : Phys, ‖s⁻¹ • y‖ = s⁻¹ * ‖y‖ := fun y => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le)]
  refine ⟨⟨mul_pos hs hη.radius_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact contDiff_const.mul (hη.smooth.comp (contDiff_id.const_smul s⁻¹))
  · intro x y hxy
    simp only [smearScale]
    rw [hη.radial (s⁻¹ • x) (s⁻¹ • y) (by rw [hnorm, hnorm, hxy])]
  · exact fun y => mul_nonneg (inv_nonneg.2 (pow_nonneg hs.le 3)) (hη.nonneg _)
  · intro y hy
    have hy' : s⁻¹ • y ∈ Function.support η := fun h0 => hy (by simp [smearScale, h0])
    have hb := hη.support_ball hy'
    rw [mem_ball, dist_zero_right, hnorm, inv_mul_lt_iff₀ hs] at hb
    rwa [mem_ball, dist_zero_right]
  · exact (hη.integrable.comp_smul (inv_ne_zero hs.ne')).const_mul _
  · simp only [smearScale]
    rw [integral_const_mul, integral_comp_inv_smul_phys hs, hη.mass_one, mul_one,
      inv_mul_cancel₀ hs3]
  · have h : ∀ y : Phys, ‖y‖ ^ 2 * smearScale s η y =
        s ^ 2 * (s ^ 3)⁻¹ * (‖s⁻¹ • y‖ ^ 2 * η (s⁻¹ • y)) := fun y => by
      rw [smearScale, hnorm]
      field_simp
    simp only [smearSecondMoment, h]
    rw [integral_const_mul, integral_comp_inv_smul_phys hs (fun z => ‖z‖ ^ 2 * η z)]
    field_simp

/-- The rescaled radial law `ν_s` is a `GreenSmear s`. -/
theorem smearScale_radialLaw_greenSmear {ζ : Coeff → ℝ} (hζ : CoeffSmear ζ) {s : ℝ}
    (hs : 0 < s) : GreenSmear s (smearScale s (radialLaw ζ)) := by
  simpa using (smearScale_greenSmear 1 (radialLaw ζ) (radialLaw_greenSmear ζ hζ) s hs).1

/-! ## Existence of a coefficient law -/

/-- A coefficient law exists: the normalized bump `a ↦ exp(-1/(1 - ‖a‖²))` on the open unit
ball. -/
theorem exists_coeffSmear : ∃ ζ : Coeff → ℝ, CoeffSmear ζ := by
  let f : Coeff → ℝ := fun a => expNegInvGlue (1 - ‖a‖ ^ 2)
  have smooth : ContDiff ℝ ∞ f :=
    expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))
  have support : Function.support f ⊆ ball 0 1 := by
    intro a ha
    have h : ¬ 1 - ‖a‖ ^ 2 ≤ 0 := fun he => ha (expNegInvGlue.zero_iff_nonpos.mpr he)
    rw [mem_ball, dist_zero_right]
    nlinarith [norm_nonneg a]
  have compact : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 1) (support.trans ball_subset_closedBall)
  set m := ∫ a, f a with hm_def
  have hm : 0 < m := smooth.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    compact (fun _ => expNegInvGlue.nonneg _) (x := 0)
    (by simp [f, expNegInvGlue.zero_iff_nonpos])
  refine ⟨fun a => m⁻¹ * f a, ⟨contDiff_const.mul smooth, fun a b h => by simp [f, h],
    fun _ => mul_nonneg (inv_nonneg.mpr hm.le) (expNegInvGlue.nonneg _), ?_,
    (smooth.continuous.integrable_of_hasCompactSupport compact).const_mul _, ?_⟩⟩
  · intro a ha
    exact support fun h => ha (by simp [h])
  · rw [integral_const_mul, ← hm_def, inv_mul_cancel₀ hm.ne']

/-! ## The reference map -/

/-- Outside the flow ball the reference map is the identity. -/
theorem referenceMap_eq_self {c : Phys} {D : ℝ} (hD : 0 < D) (ℓ t : ℝ) (a : Coeff) {x : Phys}
    (hx : 2 * D ≤ ‖x - c‖) : referenceMap c D ℓ t a x = x := by
  simp [referenceMap, cutoffAt_eq_zero hD hx]

end Transport

end ThermalCrystals.Ground
