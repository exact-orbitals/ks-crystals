import ThermalCrystals.Ground.TheoremJStatements
import ThermalCrystals.Ground.RadialPrimitiveProjection

/-!
# Theorem J: elementary properties of the chart projection Π₁

`chartPi1` is `partialWave 1` on each `X`-slice. This file proves the pointwise facts that
the scalar layer of Theorem J uses:

* the sup bound `‖Π₁f(X, y)‖ ≤ C_Π · sup_{|y'| = |y|} ‖f(X, y')‖` (`chartPi1_norm_le`);
* its asymptotic forms: Π₁ preserves `O` and `o` bounds by weights that depend on `y` only
  through `‖y‖` (`chartPi1_isBigO`, `chartPi1_isLittleO`);
* `Π₁f(X, 0) = 0`, linearity on sphere-integrable slices, scalars constant in `y` pass through.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology Asymptotics Pointwise
namespace ThermalCrystals.Ground
open AxisBootstrap

variable {d : ℕ}

/-- A bound for the three degree-one harmonics on the closed unit ball. -/
theorem exists_dipole_harmonic_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ i : Fin 3, ∀ x : Phys, ‖x‖ ≤ 1 →
    |Yk ⟨1, i⟩ x| ≤ B := by
  have h : ∀ i : Fin 3, ∃ B, ∀ x ∈ closedBall (0 : Phys) 1, ‖Yk ⟨1, i⟩ x‖ ≤ B := fun i =>
    (isCompact_closedBall (0 : Phys) 1).exists_bound_of_continuousOn
      (continuous_Yk ⟨1, i⟩).continuousOn
  choose B hB using h
  refine ⟨∑ i, |B i|, by positivity, fun i x hx => ?_⟩
  have := hB i x (mem_closedBall_zero_iff.mpr hx)
  rw [Real.norm_eq_abs] at this
  exact this.trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun j => |B j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)))

/-- The constant of the Π₁ sup bound. -/
def pi1Const : ℝ :=
  3 * (Classical.choose exists_dipole_harmonic_bound) ^ 2 * sphMeasure.real univ

theorem pi1Const_nonneg : 0 ≤ pi1Const := by
  unfold pi1Const
  have := (Classical.choose_spec exists_dipole_harmonic_bound).1
  positivity

/-- **Sup bound for `partialWave 1`.** -/
theorem partialWave_one_norm_le (u : Phys → ℂ) (y : Phys) {M : ℝ}
    (hM : ∀ ω : sphere (0 : Phys) 1, ‖u (‖y‖ • (ω : Phys))‖ ≤ M) :
    ‖partialWave 1 u y‖ ≤ pi1Const * M := by
  obtain ⟨hB0, hB⟩ := Classical.choose_spec exists_dipole_harmonic_bound
  set B := Classical.choose exists_dipole_harmonic_bound
  have hM0 : 0 ≤ M := by
    obtain ⟨ω⟩ : Nonempty (sphere (0 : Phys) 1) := by
      refine ⟨⟨EuclideanSpace.single 0 1, ?_⟩⟩
      simp
    exact (norm_nonneg _).trans (hM ω)
  have hcoef (i : Fin 3) : ‖angCoeff ⟨1, i⟩ u ‖y‖‖ ≤ B * M * sphMeasure.real univ := by
    unfold angCoeff
    refine norm_integral_le_of_norm_le_const (ae_of_all _ fun ω => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hB i ω (by simp [norm_eq_of_mem_sphere ω])) (hM ω) (norm_nonneg _) hB0
  have hunit : ‖‖y‖⁻¹ • y‖ ≤ 1 := by
    rw [norm_smul, norm_inv, norm_norm]
    by_cases hy : y = 0
    · simp [hy]
    · rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  unfold partialWave
  calc ‖∑ i : Fin (2*1+1), Yk ⟨1, i⟩ (‖y‖⁻¹ • y) • angCoeff ⟨1, i⟩ u ‖y‖‖
      ≤ ∑ i : Fin (2*1+1), ‖Yk ⟨1, i⟩ (‖y‖⁻¹ • y) • angCoeff ⟨1, i⟩ u ‖y‖‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin (2*1+1), B * (B * M * sphMeasure.real univ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hB i _ hunit) (hcoef i) (norm_nonneg _) hB0
    _ = pi1Const * M := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pi1Const]
        push_cast
        ring

/-- The chart point `(X, ‖y‖ ω)` has the same sup norm as `(X, y)`. -/
theorem chart_norm_sphere_point (z : Chart d) (ω : sphere (0 : Phys) 1) :
    ‖((z.1, ‖z.2‖ • (ω : Phys)) : Chart d)‖ = ‖z‖ := by
  rw [Prod.norm_def, Prod.norm_def]
  simp only [norm_smul, norm_norm, norm_eq_of_mem_sphere ω, mul_one]

/-- `Π₁` on the chart obeys the sup bound over the `y`-sphere through `z`. -/
theorem chartPi1_norm_le (f : Chart d → ℂ) (z : Chart d) {M : ℝ}
    (hM : ∀ ω : sphere (0 : Phys) 1, ‖f (z.1, ‖z.2‖ • (ω : Phys))‖ ≤ M) :
    ‖chartPi1 f z‖ ≤ pi1Const * M :=
  partialWave_one_norm_le _ _ hM

/-- A weight is `y`-spherical if it depends on `y` only through `‖y‖`. -/
def YSpherical (G : Chart d → ℝ) : Prop :=
  ∀ (X : Dim (2*d+1)) (y y' : Dim 1), ‖y‖ = ‖y'‖ → G (X, y) = G (X, y')

theorem ySpherical_sphere_point {G : Chart d → ℝ} (hG : YSpherical G) (z : Chart d)
    (ω : sphere (0 : Phys) 1) : G (z.1, ‖z.2‖ • (ω : Phys)) = G z := by
  have := hG z.1 (‖z.2‖ • (ω : Phys)) z.2 (by simp [norm_smul, norm_eq_of_mem_sphere ω])
  simpa using this

/-- Eventual pointwise bounds pass from `f` to `Π₁f` (same weight, constant `C_Π`). -/
theorem chartPi1_eventually_le {f : Chart d → ℂ} {G : Chart d → ℝ} (hG : YSpherical G)
    (h : ∀ᶠ z in 𝓝 (0 : Chart d), ‖f z‖ ≤ G z) :
    ∀ᶠ z in 𝓝 (0 : Chart d), ‖chartPi1 f z‖ ≤ pi1Const * G z := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp h
  refine Filter.mem_of_superset (ball_mem_nhds 0 hδ) fun z hz => ?_
  refine chartPi1_norm_le f z fun ω => ?_
  have hmem : ((z.1, ‖z.2‖ • (ω : Phys)) : Chart d) ∈ ball (0 : Chart d) δ := by
    rw [mem_ball_zero_iff, chart_norm_sphere_point]
    exact mem_ball_zero_iff.mp hz
  have h' : ‖f (z.1, ‖z.2‖ • (ω : Phys))‖ ≤ G (z.1, ‖z.2‖ • (ω : Phys)) := hball hmem
  rwa [ySpherical_sphere_point hG z ω] at h'

/-- **Π₁ preserves `O` bounds** by `y`-spherical weights. -/
theorem chartPi1_isBigO {f : Chart d → ℂ} {G : Chart d → ℝ} (hG : YSpherical G)
    (h : f =O[𝓝 0] G) : chartPi1 f =O[𝓝 0] G := by
  obtain ⟨C, hC⟩ := h.bound
  have hG' : YSpherical (fun z => C * ‖G z‖) := fun X y y' hy => by
    simp only [hG X y y' hy]
  refine Asymptotics.IsBigO.of_bound (pi1Const * C) ?_
  filter_upwards [chartPi1_eventually_le hG' hC] with z hz
  rw [mul_assoc]
  exact hz

/-- **Π₁ preserves `o` bounds** by `y`-spherical weights. -/
theorem chartPi1_isLittleO {f : Chart d → ℂ} {G : Chart d → ℝ} (hG : YSpherical G)
    (h : f =o[𝓝 0] G) : chartPi1 f =o[𝓝 0] G := by
  refine Asymptotics.IsLittleO.of_bound fun ε hε => ?_
  have hc : 0 < ε / (pi1Const + 1) := div_pos hε (by linarith [pi1Const_nonneg])
  have hG' : YSpherical (fun z => ε / (pi1Const + 1) * ‖G z‖) := fun X y y' hy => by
    simp only [hG X y y' hy]
  filter_upwards [chartPi1_eventually_le hG' (h.bound hc)] with z hz
  refine hz.trans ?_
  have hp := pi1Const_nonneg
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [mul_div_assoc']
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- The usual weights are `y`-spherical. -/
theorem ySpherical_radius_rpow (p : ℝ) : YSpherical (fun z : Chart d => radius z ^ p) :=
  fun X y y' hy => by simp only [radius, hy]

theorem ySpherical_mixed (p q : ℝ) :
    YSpherical (fun z : Chart d => ‖z.1‖ ^ p * ‖z.2‖ ^ q) :=
  fun X y y' hy => by simp only [hy]

/-- Scalars depending only on `X` pass through Π₁. -/
theorem chartPi1_mul_left (c : Dim (2*d+1) → ℂ) (f : Chart d → ℂ) :
    chartPi1 (fun z => c z.1 * f z) = fun z => c z.1 * chartPi1 f z := by
  funext z
  unfold chartPi1
  simpa [smul_eq_mul] using congrFun (partialWave_smul 1 (c z.1) (fun y : Phys => f (z.1, y))) z.2

theorem chartPi1_neg (f : Chart d → ℂ) : chartPi1 (fun z => -f z) = fun z => -chartPi1 f z := by
  have := chartPi1_mul_left (fun _ => (-1 : ℂ)) f
  simpa using this


/-! ## Parity on the unit sphere -/

/-- The antipodal map of the unit sphere, as a homeomorphism. -/
theorem neg_mem_unitSphere (ω : sphere (0 : Phys) 1) : -(ω : Phys) ∈ sphere (0 : Phys) 1 :=
  mem_sphere_zero_iff_norm.mpr (by rw [norm_neg]; exact norm_eq_of_mem_sphere ω)

def sphereNegFun (ω : sphere (0 : Phys) 1) : sphere (0 : Phys) 1 :=
  ⟨-(ω : Phys), neg_mem_unitSphere ω⟩

theorem continuous_sphereNegFun : Continuous sphereNegFun :=
  (continuous_neg.comp continuous_subtype_val).subtype_mk neg_mem_unitSphere

def sphereNeg : sphere (0 : Phys) 1 ≃ₜ sphere (0 : Phys) 1 where
  toFun := sphereNegFun
  invFun := sphereNegFun
  left_inv ω := by ext1; simp [sphereNegFun]
  right_inv ω := by ext1; simp [sphereNegFun]
  continuous_toFun := continuous_sphereNegFun
  continuous_invFun := continuous_sphereNegFun

@[simp] theorem sphereNeg_coe (ω : sphere (0 : Phys) 1) : ((sphereNeg ω : sphere (0 : Phys) 1) : Phys) = -(ω : Phys) :=
  rfl

/-- The sphere measure is invariant under the antipodal map. -/
theorem sphMeasure_sphereNeg : MeasurePreserving sphereNeg sphMeasure sphMeasure := by
  refine ⟨sphereNeg.continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply sphereNeg.continuous.measurable hs,
    Measure.toSphere_apply' _ (sphereNeg.continuous.measurable hs), Measure.toSphere_apply' _ hs]
  congr 1
  let g : Phys ≃ₜ Phys := (LinearIsometryEquiv.neg ℝ (E := Phys)).toHomeomorph
  have hg : MeasurePreserving g (volume : Measure Phys) volume :=
    (LinearIsometryEquiv.neg ℝ (E := Phys)).measurePreserving
  have hset : Ioo (0 : ℝ) 1 • ((↑) '' (sphereNeg ⁻¹' s) : Set Phys) =
      g ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s : Set Phys)) := by
    ext x
    simp only [Set.mem_smul, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨t, ht, _, ⟨ω, hω, rfl⟩, rfl⟩
      exact ⟨t, ht, _, ⟨sphereNeg ω, hω, rfl⟩, by simp [g]⟩
    · rintro ⟨t, ht, _, ⟨ω, hω, rfl⟩, hx⟩
      have hω' : sphereNeg (sphereNeg ω) = ω := Subtype.ext (by simp [sphereNeg, sphereNegFun])
      refine ⟨t, ht, _, ⟨sphereNeg ω, by rw [hω']; exact hω, rfl⟩, ?_⟩
      have : -x = t • (ω : Phys) := by simpa [g] using hx.symm
      simp [← this]
  rw [hset]
  have hg' : MeasurePreserving g.toMeasurableEquiv volume volume := hg
  exact hg'.measure_preimage_equiv _

/-- Integrals over the sphere are invariant under the antipodal map. -/
theorem integral_sphere_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : sphere (0 : Phys) 1 → E) :
    ∫ ω, f (sphereNeg ω) ∂sphMeasure = ∫ ω, f ω ∂sphMeasure :=
  sphMeasure_sphereNeg.integral_comp sphereNeg.measurableEmbedding f

theorem Yk_one_neg (i : Fin 3) (x : Phys) : Yk ⟨1, i⟩ (-x) = -Yk ⟨1, i⟩ x := by
  have := sphHarm_smul 1 i (-1) x
  simpa using this

/-- **Π₁ kills even functions.** -/
theorem partialWave_one_eq_zero_of_even (u : Phys → ℂ) (heven : ∀ y, u (-y) = u y)
    (y : Phys) : partialWave 1 u y = 0 := by
  have hc (i : Fin 3) (r : ℝ) : angCoeff ⟨1, i⟩ u r = 0 := by
    have h := integral_sphere_neg (fun ω : sphere (0 : Phys) 1 => Yk ⟨1, i⟩ ω • u (r • (ω : Phys)))
    simp only [sphereNeg_coe, Yk_one_neg, smul_neg, heven, neg_smul] at h
    rw [integral_neg] at h
    unfold angCoeff
    have := h
    linear_combination (-1/2 : ℂ) * this
  unfold partialWave
  exact Finset.sum_eq_zero fun i _ => by rw [hc i, smul_zero]

/-- `partialWave 1` is odd. -/
theorem partialWave_one_neg (u : Phys → ℂ) (y : Phys) :
    partialWave 1 u (-y) = -partialWave 1 u y := by
  unfold partialWave
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [norm_neg, smul_neg, Yk_one_neg, neg_smul]

/-- `partialWave d` reads only the sphere through `y`. -/
theorem partialWave_congr_sphere (dd : ℕ) {u v : Phys → ℂ} {y : Phys}
    (h : ∀ ω : sphere (0 : Phys) 1, u (‖y‖ • (ω : Phys)) = v (‖y‖ • (ω : Phys))) :
    partialWave dd u y = partialWave dd v y := by
  unfold partialWave angCoeff
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  exact integral_congr_ae (ae_of_all _ fun ω => by simp only [h ω])

/-- Pointwise additivity of `partialWave` on sphere-integrable slices. -/
theorem partialWave_add_of_integrable (dd : ℕ) {u v : Phys → ℂ} {y : Phys}
    (hu : Integrable (fun ω : sphere (0 : Phys) 1 => u (‖y‖ • (ω : Phys))) sphMeasure)
    (hv : Integrable (fun ω : sphere (0 : Phys) 1 => v (‖y‖ • (ω : Phys))) sphMeasure) :
    partialWave dd (fun x => u x + v x) y = partialWave dd u y + partialWave dd v y := by
  unfold partialWave
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [angCoeff_add _ hu hv, smul_add]

end ThermalCrystals.Ground
