module

public import ThermalCrystals.Ground.HarmonicPolynomial

/-!
# Spherical harmonics: orthonormality and completeness in `L²(S²)`

A finite orthonormal family
`sphHarm d : Fin (2*d+1) → Phys → ℝ` of homogeneous harmonic polynomials of degree `d`,
orthonormal in `L²(S²)` for `Measure.toSphere`, whose span over all `d` is dense.

* `integral_radial_mul_homogeneous`: polar coordinates for `ψ(|x|) h(x)` with `h` homogeneous.
* `integral_harm_mul_eq_zero`: solid harmonics of different degrees are orthogonal on `S²`
  (Green's identity, written as integration by parts on `ℝ³` against a radial `C¹` cutoff).
* `eq_zero_of_sphL2_eq_zero`: a homogeneous polynomial vanishing in `L²(S²)` is zero.
* `finrank_harmSpace`: `dim harmSpace d = 2d + 1`, and `harmUpTo_eq_polyL2`: the restrictions of
  polynomials of degree `≤ D + 1` are the orthogonal sum of the solid harmonics of degree
  `≤ D + 1`, by counting dimensions.
* `sphHarm`, `sphHarmLp`, `orthonormal_sphHarm`, `sphHarmBasis`: the Hilbert basis of
  `L²(S²)` indexed by `Σ d, Fin (2*d+1)` (Stone–Weierstrass for density).
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter MvPolynomial Module Topology
open scoped ENNReal InnerProductSpace

namespace ThermalCrystals.Ground

/-- Surface measure on the unit sphere of `ℝ³` (total mass `4π`). -/
abbrev sphMeasure : Measure (sphere (0 : Phys) 1) := (volume : Measure Phys).toSphere

/-! ## Polar coordinates for homogeneous integrands -/

/-- **Polar coordinates.** For `h` positively homogeneous of degree `m` and any radial profile
`ψ`, `∫ ψ(|x|) h(x) dx = (∫₀^∞ r^{m+2} ψ(r) dr) ∫_{S²} h dσ`. No integrability is needed: both
sides use Bochner integrals, and the product formula holds unconditionally. -/
theorem integral_radial_mul_homogeneous {m : ℕ} {h : Phys → ℝ}
    (hh : ∀ c : ℝ, 0 < c → ∀ x, h (c • x) = c ^ m * h x) (ψ : ℝ → ℝ) :
    ∫ x, ψ ‖x‖ * h x = (∫ r in Ioi (0 : ℝ), r ^ (m + 2) * ψ r) * ∫ ω, h ω ∂sphMeasure := by
  let ν := Measure.volumeIoiPow 2
  let e := homeomorphUnitSphereProd Phys
  have hpunct : MeasurableSet ({0}ᶜ : Set Phys) := (measurableSet_singleton 0).compl
  have he : MeasurePreserving e ((volume : Measure Phys).comap (↑)) (sphMeasure.prod ν) := by
    have h := (volume : Measure Phys).measurePreserving_homeomorphUnitSphereProd
    simpa [e, ν, finrank_euclideanSpace] using h
  let G : sphere (0 : Phys) 1 × Ioi (0 : ℝ) → ℝ := fun p => h p.1 * ((p.2 : ℝ) ^ m * ψ p.2)
  have hcomp (z : ({0}ᶜ : Set Phys)) : G (e z) = ψ ‖(z : Phys)‖ * h z := by
    have hz : (z : Phys) ≠ 0 := z.2
    have hn : 0 < ‖(z : Phys)‖ := norm_pos_iff.2 hz
    have hx : (z : Phys) = ‖(z : Phys)‖ • (‖(z : Phys)‖⁻¹ • (z : Phys)) := by
      rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    simp only [G, e, homeomorphUnitSphereProd_apply_snd_coe, homeomorphUnitSphereProd_apply_fst_coe]
    have hh' := hh _ hn (‖(z : Phys)‖⁻¹ • (z : Phys))
    rw [← hx] at hh'
    rw [hh']
    ring
  calc ∫ x, ψ ‖x‖ * h x
      = ∫ z : ({0}ᶜ : Set Phys), ψ ‖(z : Phys)‖ * h z ∂((volume : Measure Phys).comap (↑)) := by
        rw [integral_subtype_comap hpunct (fun x => ψ ‖x‖ * h x), restrict_compl_singleton]
    _ = ∫ z : ({0}ᶜ : Set Phys), G (e z) ∂((volume : Measure Phys).comap (↑)) := by
        simp only [hcomp]
    _ = ∫ p, G p ∂(sphMeasure.prod ν) := he.integral_comp (Homeomorph.measurableEmbedding e) G
    _ = (∫ ω, h ω ∂sphMeasure) * ∫ r : Ioi (0 : ℝ), (r : ℝ) ^ m * ψ r ∂ν :=
        integral_prod_mul (fun ω : sphere (0 : Phys) 1 => h ω) (fun r : Ioi (0 : ℝ) => (r : ℝ) ^ m * ψ r)
    _ = _ := by
        rw [mul_comm]
        congr 1
        simp only [ν, Measure.volumeIoiPow, ENNReal.ofReal]
        rw [integral_withDensity_eq_integral_smul, integral_subtype_comap measurableSet_Ioi
          (fun a : ℝ => Real.toNNReal (a ^ 2) • (a ^ m * ψ a))]
        · refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
          rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg (le_of_lt hr) _), smul_eq_mul]
          ring
        · exact (measurable_subtype_coe.pow_const _).real_toNNReal

/-! ## Restriction of polynomials to the sphere -/

/-- The `i`-th coordinate on the unit sphere. -/
def sphCoord (i : Fin 3) : C(sphere (0 : Phys) 1, ℝ) :=
  ⟨fun ω => (ω : Phys) i, by fun_prop⟩

/-- Restriction of polynomials to the unit sphere, as an algebra map into `C(S², ℝ)`. -/
def sphRestrict : Poly3 →ₐ[ℝ] C(sphere (0 : Phys) 1, ℝ) := aeval sphCoord

theorem sphRestrict_apply (p : Poly3) (ω : sphere (0 : Phys) 1) :
    sphRestrict p ω = peval p ω := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [sphRestrict]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [sphRestrict] at hp ⊢
    simp [hp, sphCoord]

/-- Restriction of polynomials to `L²(S²)`. -/
def sphL2 : Poly3 →ₗ[ℝ] Lp ℝ 2 sphMeasure :=
  (ContinuousMap.toLp 2 sphMeasure ℝ).toLinearMap ∘ₗ sphRestrict.toLinearMap

theorem sphL2_apply (p : Poly3) : sphL2 p = ContinuousMap.toLp 2 sphMeasure ℝ (sphRestrict p) :=
  rfl

theorem inner_sphL2 (p q : Poly3) :
    ⟪sphL2 p, sphL2 q⟫_ℝ = ∫ ω, peval p ω * peval q ω ∂sphMeasure := by
  rw [sphL2_apply, sphL2_apply, ContinuousMap.inner_toLp]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp [sphRestrict_apply, mul_comm]

/-- The surface measure charges every nonempty open subset of the sphere. -/
instance sphMeasure_isOpenPosMeasure : sphMeasure.IsOpenPosMeasure := by
  refine ⟨fun U hU hne => ?_⟩
  obtain ⟨ω, hω⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU ω hω
  have h1 := (volume : Measure Phys).toSphereBallBound_mul_measure_unitBall_le_toSphere_ball hε ω
  have hpos : (0 : ℝ≥0∞) < (Measure.toSphereBallBound (finrank ℝ Phys) ε : ℝ≥0∞) *
      (volume : Measure Phys) (ball 0 1) :=
    ENNReal.mul_pos (by exact_mod_cast (Measure.toSphereBallBound_pos _ ε).ne')
      (measure_ball_pos _ _ one_pos).ne'
  exact (lt_of_lt_of_le hpos (h1.trans (measure_mono hball))).ne'

/-- A homogeneous polynomial whose restriction to the sphere vanishes in `L²` is zero. -/
theorem eq_zero_of_sphL2_eq_zero {d : ℕ} {p : Poly3} (hp : p.IsHomogeneous d)
    (h0 : sphL2 p = 0) : p = 0 := by
  have hc : sphRestrict p = 0 := by
    refine ContinuousMap.toLp_injective sphMeasure (p := 2) (𝕜 := ℝ) ?_
    rw [map_zero]
    exact h0
  have hS (ω : sphere (0 : Phys) 1) : peval p ω = 0 := by
    rw [← sphRestrict_apply, hc, ContinuousMap.zero_apply]
  have hall (x : Phys) : peval p x = 0 := by
    by_cases hx : x = 0
    · let ω₀ : sphere (0 : Phys) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
      have : x = (0 : ℝ) • (ω₀ : Phys) := by simp [hx]
      rw [this, peval_smul hp, hS, mul_zero]
    · have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
      let ω : sphere (0 : Phys) 1 := ⟨‖x‖⁻¹ • x, by simp [norm_smul, hn.ne']⟩
      have : x = ‖x‖ • (ω : Phys) := by
        simp only [ω, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
      rw [this, peval_smul hp, hS, mul_zero]
  refine hp.funext (isHomogeneous_zero _ _ _) fun r => ?_
  simpa [peval] using hall (WithLp.toLp 2 r)

/-! ## Orthogonality of different degrees -/

/-- The profile `t ↦ (max (1 - t) 0)²` of the radial cutoff. -/
def cutProfile (t : ℝ) : ℝ := max (1 - t) 0 ^ 2

theorem hasDerivAt_cutProfile (t : ℝ) :
    HasDerivAt cutProfile (-2 * max (1 - t) 0) t := by
  rcases lt_trichotomy t 1 with ht | rfl | ht
  · have hloc : (fun s => (1 - s) ^ 2) =ᶠ[𝓝 t] cutProfile := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      simp [cutProfile, max_eq_left (sub_nonneg.2 (le_of_lt (show s < 1 from hs)))]
    have h := ((hasDerivAt_id t).const_sub 1).pow 2
    rw [max_eq_left (sub_nonneg.2 ht.le)]
    convert h.congr_of_eventuallyEq hloc.symm using 1
    simp
  · rw [hasDerivAt_iff_isLittleO]
    simp only [sub_self, max_self, mul_zero, smul_zero, sub_zero]
    have hsq : (fun s : ℝ => (s - 1) ^ 2) =o[𝓝 1] fun s => s - 1 := by
      have h := (Asymptotics.isLittleO_pow_id (𝕜 := ℝ) (n := 2) (by norm_num)).comp_tendsto
        (tendsto_sub_nhds_zero_iff.2 (tendsto_id (x := 𝓝 (1 : ℝ))))
      simpa [Function.comp_def] using h
    refine Asymptotics.IsBigO.trans_isLittleO ?_ hsq
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun s => ?_)
    simp only [cutProfile, sub_self, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero, Real.norm_eq_abs, one_mul]
    rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
    have h1 : max (1 - s) 0 ≤ |s - 1| := max_le (by rw [abs_sub_comm]; exact le_abs_self _)
      (abs_nonneg _)
    calc max (1 - s) 0 ^ 2 ≤ |s - 1| ^ 2 := pow_le_pow_left₀ (le_max_right _ _) h1 2
      _ = (s - 1) ^ 2 := sq_abs _
  · have hloc : (fun _ => (0 : ℝ)) =ᶠ[𝓝 t] cutProfile := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      simp [cutProfile, max_eq_right (sub_nonpos.2 (le_of_lt (show 1 < s from hs)))]
    rw [max_eq_right (sub_nonpos.2 ht.le), mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hloc.symm

/-- The radial cutoff `η(x) = (max (1 - |x|²) 0)²`. -/
def cutoff3 (x : Phys) : ℝ := cutProfile (‖x‖ ^ 2)

theorem hasFDerivAt_cutoff3 (x : Phys) :
    HasFDerivAt cutoff3 ((-4 * max (1 - ‖x‖ ^ 2) 0) • innerSL ℝ x) x := by
  have h := (hasDerivAt_cutProfile (‖x‖ ^ 2)).comp_hasFDerivAt x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  refine h.congr_fderiv ?_
  ext v
  simp
  ring

theorem fderiv_cutoff3_single (x : Phys) (i : Fin 3) :
    fderiv ℝ cutoff3 x (EuclideanSpace.single i 1) = -4 * max (1 - ‖x‖ ^ 2) 0 * x i := by
  rw [(hasFDerivAt_cutoff3 x).fderiv]
  simp [EuclideanSpace.inner_single_right]

theorem continuous_cutoff3 : Continuous cutoff3 :=
  continuous_iff_continuousAt.2 fun x => (hasFDerivAt_cutoff3 x).continuousAt

theorem cutoff3_eq_zero {x : Phys} (hx : x ∉ closedBall (0 : Phys) 1) : cutoff3 x = 0 := by
  have h1 : 1 < ‖x‖ := by simpa using hx
  have h2 : 1 ≤ ‖x‖ ^ 2 := by nlinarith
  simp [cutoff3, cutProfile, max_eq_right (sub_nonpos.2 h2)]

theorem hasCompactSupport_cutoff3 : HasCompactSupport cutoff3 :=
  HasCompactSupport.intro (isCompact_closedBall 0 1) fun _ hx => cutoff3_eq_zero hx

theorem hasCompactSupport_radialWeight :
    HasCompactSupport fun x : Phys => max (1 - ‖x‖ ^ 2) 0 := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Phys) 1) fun x hx => ?_
  have h1 : 1 < ‖x‖ := by simpa using hx
  have h2 : 1 ≤ ‖x‖ ^ 2 := by nlinarith
  exact max_eq_right (sub_nonpos.2 h2)

/-- The radial moment of the cutoff weight is positive. -/
theorem radialWeight_moment_pos (m : ℕ) :
    0 < ∫ r in Ioi (0 : ℝ), r ^ (m + 2) * max (1 - r ^ 2) 0 := by
  have hcont : Continuous fun r : ℝ => r ^ (m + 2) * max (1 - r ^ 2) 0 := by fun_prop
  have hzero : ∀ r ∈ Ioi (0 : ℝ) \ Ioc 0 1, r ^ (m + 2) * max (1 - r ^ 2) 0 = 0 := by
    intro r hr
    have h1 : 1 < r := by
      simp only [Set.mem_sdiff, mem_Ioi, mem_Ioc, not_and, not_le] at hr
      exact hr.2 hr.1
    have h2 : 1 ≤ r ^ 2 := by nlinarith
    rw [max_eq_right (sub_nonpos.2 h2), mul_zero]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self hzero,
    ← intervalIntegral.integral_of_le zero_le_one]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (hcont.intervalIntegrable _ _)
    (fun r hr => ?_) zero_lt_one
  have h2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have : 0 < max (1 - r ^ 2) 0 := lt_max_of_lt_left (by linarith)
  exact mul_pos (pow_pos hr.1 _) this

theorem fderiv_peval_single (p : Poly3) (x : Phys) (i : Fin 3) :
    fderiv ℝ (peval p) x (EuclideanSpace.single i 1) = peval (pderiv i p) x := by
  rw [fderiv_peval_apply]
  simp

/-- The vector field of Green's identity, componentwise. -/
def greenPoly (p q : Poly3) (i : Fin 3) : Poly3 := p * pderiv i q - q * pderiv i p

theorem sum_pderiv_greenPoly (p q : Poly3) :
    ∑ i, pderiv i (greenPoly p q i) = p * polyLap q - q * polyLap p := by
  simp only [greenPoly, polyLap_apply, map_sub, Derivation.leibniz, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **Orthogonality of solid harmonics of different degrees on `S²`.** -/
theorem integral_harm_mul_eq_zero {d e : ℕ} (hde : d ≠ e) {p q : Poly3}
    (hp : p ∈ harmSpace d) (hq : q ∈ harmSpace e) :
    ∫ ω, peval p ω * peval q ω ∂sphMeasure = 0 := by
  obtain ⟨hph, hpl⟩ := mem_harmSpace.1 hp
  obtain ⟨hqh, hql⟩ := mem_harmSpace.1 hq
  let w : Phys → ℝ := fun x => max (1 - ‖x‖ ^ 2) 0
  have hwc : Continuous w := by fun_prop
  -- integration by parts in each coordinate
  have hibp (i : Fin 3) :
      ∫ x, cutoff3 x * peval (pderiv i (greenPoly p q i)) x =
        ∫ x, 4 * w x * (x i * peval (greenPoly p q i) x) := by
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Phys))
      (f := cutoff3) (g := peval (greenPoly p q i)) (v := EuclideanSpace.single i 1) ?_ ?_ ?_
      (fun x _ => (hasFDerivAt_cutoff3 x).differentiableAt)
      (fun x _ => differentiable_peval _ x)
    · simp only [fderiv_peval_single, fderiv_cutoff3_single] at h
      rw [h, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [w]
      ring
    · simp only [fderiv_cutoff3_single]
      exact ((((continuous_const.mul hwc).mul (EuclideanSpace.proj i).continuous).mul
        (continuous_peval _))).integrable_of_hasCompactSupport
        ((hasCompactSupport_radialWeight.mul_left.mul_right).mul_right)
    · simp only [fderiv_peval_single]
      exact (continuous_cutoff3.mul (continuous_peval _)).integrable_of_hasCompactSupport
        hasCompactSupport_cutoff3.mul_right
    · exact (continuous_cutoff3.mul (continuous_peval _)).integrable_of_hasCompactSupport
        hasCompactSupport_cutoff3.mul_right
  have hint (i : Fin 3) :
      Integrable (fun x => cutoff3 x * peval (pderiv i (greenPoly p q i)) x) :=
    (continuous_cutoff3.mul (continuous_peval _)).integrable_of_hasCompactSupport
      hasCompactSupport_cutoff3.mul_right
  have hint' (i : Fin 3) :
      Integrable (fun x : Phys => 4 * w x * (x i * peval (greenPoly p q i) x)) :=
    (((continuous_const.mul hwc).mul ((EuclideanSpace.proj i).continuous.mul
      (continuous_peval _)))).integrable_of_hasCompactSupport
      (hasCompactSupport_radialWeight.mul_left.mul_right)
  have hL : ∑ i, ∫ x, cutoff3 x * peval (pderiv i (greenPoly p q i)) x = 0 := by
    rw [← integral_finsetSum _ fun i _ => hint i]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
    simp only [← Finset.mul_sum, ← peval_sum, sum_pderiv_greenPoly, hpl, hql, mul_zero,
      sub_zero, peval_zero, Pi.zero_apply]
  have hR : ∑ i, ∫ x, 4 * w x * (x i * peval (greenPoly p q i) x) =
      ∫ x, (4 * ((e : ℝ) - d) * max (1 - ‖x‖ ^ 2) 0) * (peval p x * peval q x) := by
    rw [← integral_finsetSum _ fun i _ => hint' i]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have he1 := peval_euler hqh x
    have he2 := peval_euler hph x
    simp only [greenPoly, peval_sub, peval_mul, ← Finset.mul_sum, mul_sub,
      Finset.sum_sub_distrib] at he1 he2 ⊢
    have h3 : ∑ i : Fin 3, x i * (peval p x * peval (pderiv i q) x) =
        peval p x * ∑ i : Fin 3, x i * peval (pderiv i q) x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h4 : ∑ i : Fin 3, x i * (peval q x * peval (pderiv i p) x) =
        peval q x * ∑ i : Fin 3, x i * peval (pderiv i p) x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h3, h4, he1, he2]
    simp only [w]
    ring
  have hzero : ∫ x, (fun t : ℝ => 4 * ((e : ℝ) - d) * max (1 - t ^ 2) 0) ‖x‖ *
      (peval p x * peval q x) = 0 := by
    have h := hL
    simp only [hibp] at h
    rw [hR] at h
    simpa using h
  have hhom : ∀ c : ℝ, 0 < c → ∀ x, (fun x => peval p x * peval q x) (c • x) =
      c ^ (d + e) * (fun x => peval p x * peval q x) x := by
    intro c _ x
    simp only [peval_smul hph, peval_smul hqh]
    ring
  have key := integral_radial_mul_homogeneous (h := fun x => peval p x * peval q x) hhom (fun t : ℝ => 4 * ((e : ℝ) - d) * max (1 - t ^ 2) 0)
  beta_reduce at key hzero
  rw [key] at hzero
  have hmom : ∫ r in Ioi (0 : ℝ), r ^ (d + e + 2) * (4 * ((e : ℝ) - d) * max (1 - r ^ 2) 0) =
      (4 * ((e : ℝ) - d)) * ∫ r in Ioi (0 : ℝ), r ^ (d + e + 2) * max (1 - r ^ 2) 0 := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun r _ => by ring
  rw [hmom] at hzero
  have hc : (4 * ((e : ℝ) - d)) ≠ 0 := by
    have : (e : ℝ) ≠ d := by exact_mod_cast hde.symm
    exact mul_ne_zero (by norm_num) (sub_ne_zero.2 this)
  rcases mul_eq_zero.1 hzero with h | h
  · rcases mul_eq_zero.1 h with h' | h'
    · exact absurd h' hc
    · exact absurd h' (radialWeight_moment_pos _).ne'
  · exact h

/-! ## Solid harmonics in `L²(S²)` and the dimension count -/

/-- The degree-`d` spherical harmonics, as a subspace of `L²(S²)`. -/
def harmL2 (d : ℕ) : Submodule ℝ (Lp ℝ 2 sphMeasure) := (harmSpace d).map sphL2

theorem harmL2_isOrtho {d e : ℕ} (hde : d ≠ e) : harmL2 d ⟂ harmL2 e := by
  rw [Submodule.isOrtho_iff_inner_eq]
  intro u hu v hv
  obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.1 hu
  obtain ⟨q, hq, rfl⟩ := Submodule.mem_map.1 hv
  rw [inner_sphL2]
  exact integral_harm_mul_eq_zero hde hp hq

instance finiteDimensional_harmL2 (d : ℕ) : FiniteDimensional ℝ (harmL2 d) :=
  Module.Finite.map _ _

theorem injective_sphL2_harmSpace (d : ℕ) : Function.Injective (sphL2.domRestrict (harmSpace d)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro p hp
  exact Subtype.ext (eq_zero_of_sphL2_eq_zero (mem_harmSpace.1 p.2).1 hp)

theorem finrank_harmL2_eq (d : ℕ) : finrank ℝ (harmL2 d) = finrank ℝ (harmSpace d) := by
  rw [harmL2, ← LinearMap.range_domRestrict]
  exact LinearMap.finrank_range_of_inj (injective_sphL2_harmSpace d)

/-- The spherical harmonics of degree at most `D`. -/
def harmUpTo : ℕ → Submodule ℝ (Lp ℝ 2 sphMeasure)
  | 0 => harmL2 0
  | D + 1 => harmUpTo D ⊔ harmL2 (D + 1)

theorem harmUpTo_isOrtho : ∀ D e : ℕ, D < e → harmUpTo D ⟂ harmL2 e
  | 0, _, h => harmL2_isOrtho (by omega)
  | D + 1, e, h => Submodule.isOrtho_sup_left.2 ⟨harmUpTo_isOrtho D e (by omega),
      harmL2_isOrtho (by omega)⟩

theorem finiteDimensional_harmUpTo : ∀ D, FiniteDimensional ℝ (harmUpTo D)
  | 0 => by
    show FiniteDimensional ℝ (harmL2 0)
    infer_instance
  | D + 1 => by
    have := finiteDimensional_harmUpTo D
    exact Submodule.finiteDimensional_sup _ _

theorem finrank_harmUpTo : ∀ D,
    finrank ℝ (harmUpTo D) = ∑ d ∈ Finset.range (D + 1), finrank ℝ (harmSpace d)
  | 0 => by
    show finrank ℝ (harmL2 0) = _
    simp [finrank_harmL2_eq]
  | D + 1 => by
    have := finiteDimensional_harmUpTo D
    have h := Submodule.finrank_sup_add_finrank_inf_eq (harmUpTo D) (harmL2 (D + 1))
    rw [disjoint_iff.1 (harmUpTo_isOrtho D (D + 1) (by omega)).disjoint, finrank_bot,
      add_zero] at h
    rw [Finset.sum_range_succ, ← finrank_harmUpTo D, ← finrank_harmL2_eq, ← h]
    rfl

/-- Restrictions to `S²` of polynomials of total degree at most `D`. -/
def polyL2 (D : ℕ) : Submodule ℝ (Lp ℝ 2 sphMeasure) :=
  (restrictTotalDegree (Fin 3) ℝ D).map sphL2

theorem polyL2_mono {D E : ℕ} (h : D ≤ E) : polyL2 D ≤ polyL2 E :=
  Submodule.map_mono fun _ hp => (mem_restrictTotalDegree _ _ _).2
    (((mem_restrictTotalDegree _ _ _).1 hp).trans h)

theorem harmL2_le_polyL2 {d D : ℕ} (h : d ≤ D) : harmL2 d ≤ polyL2 D :=
  Submodule.map_mono fun _ hp => (mem_restrictTotalDegree _ _ _).2
    (((mem_harmSpace.1 hp).1.totalDegree_le).trans h)

theorem harmUpTo_le_polyL2 : ∀ D, harmUpTo D ≤ polyL2 D
  | 0 => harmL2_le_polyL2 le_rfl
  | D + 1 => sup_le ((harmUpTo_le_polyL2 D).trans (polyL2_mono (Nat.le_succ D)))
      (harmL2_le_polyL2 le_rfl)

/-- `|x|²` as a polynomial. -/
def normSqPoly : Poly3 := ∑ i : Fin 3, X i ^ 2

theorem isHomogeneous_normSqPoly : normSqPoly.IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X_pow i 2

theorem sphRestrict_normSqPoly : sphRestrict normSqPoly = 1 := by
  ext ω
  have hω : ‖(ω : Phys)‖ = 1 := by simp
  have h := EuclideanSpace.norm_eq (ω : Phys)
  rw [hω, eq_comm, Real.sqrt_eq_one] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  simp [sphRestrict_apply, normSqPoly, h]

theorem sphL2_normSqPoly_pow_mul (j : ℕ) (q : Poly3) : sphL2 (normSqPoly ^ j * q) = sphL2 q := by
  simp [sphL2_apply, map_mul, map_pow, sphRestrict_normSqPoly]

theorem sphL2_homog_mem {D k : ℕ} (hk : k ≤ D + 1) {c : Poly3} (hc : c.IsHomogeneous k) :
    sphL2 c ∈ (homogeneousSubmodule (Fin 3) ℝ (D + 1)).map sphL2 ⊔
      (homogeneousSubmodule (Fin 3) ℝ D).map sphL2 := by
  obtain ⟨j, hj⟩ : ∃ j, k + 2 * j = D + 1 ∨ k + 2 * j = D := ⟨(D + 1 - k) / 2, by omega⟩
  have hh : (normSqPoly ^ j * c).IsHomogeneous (k + 2 * j) := by
    have := (isHomogeneous_normSqPoly.pow j).mul hc
    rwa [add_comm] at this
  rw [← sphL2_normSqPoly_pow_mul j c]
  rcases hj with hj | hj
  · rw [hj] at hh
    exact Submodule.mem_sup_left (Submodule.mem_map_of_mem ((mem_homogeneousSubmodule _ _).2 hh))
  · rw [hj] at hh
    exact Submodule.mem_sup_right (Submodule.mem_map_of_mem ((mem_homogeneousSubmodule _ _).2 hh))

theorem polyL2_succ_le (D : ℕ) :
    polyL2 (D + 1) ≤ (homogeneousSubmodule (Fin 3) ℝ (D + 1)).map sphL2 ⊔
      (homogeneousSubmodule (Fin 3) ℝ D).map sphL2 := by
  intro u hu
  obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.1 hu
  rw [mem_restrictTotalDegree] at hp
  rw [← sum_homogeneousComponent p, map_sum]
  exact Submodule.sum_mem _ fun k hk =>
    sphL2_homog_mem (by have := Finset.mem_range.1 hk; omega) (homogeneousComponent_isHomogeneous k p)

theorem two_mul_choose_two (n : ℕ) : 2 * (n + 2).choose 2 = (n + 2) * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have a : (n + 3).choose 2 = (n + 2).choose 1 + (n + 2).choose 2 := Nat.choose_succ_succ (n + 2) 1
    rw [Nat.choose_one_right] at a
    rw [show n + 1 + 2 = n + 3 by ring, a]
    nlinarith [ih]

theorem finrank_polyL2_le (D : ℕ) : finrank ℝ (polyL2 (D + 1)) ≤ (D + 2) ^ 2 := by
  have : FiniteDimensional ℝ (polyL2 (D + 1)) := Submodule.finiteDimensional_of_le (polyL2_succ_le D)
  refine (Submodule.finrank_mono (polyL2_succ_le D)).trans ?_
  refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_
  have h1 := Submodule.finrank_map_le sphL2 (homogeneousSubmodule (Fin 3) ℝ (D + 1))
  have h2 := Submodule.finrank_map_le sphL2 (homogeneousSubmodule (Fin 3) ℝ D)
  rw [finrank_homogeneous] at h1 h2
  have e1 := two_mul_choose_two (D + 1)
  have e2 := two_mul_choose_two D
  rw [show D + 1 + 2 = D + 3 by ring] at e1 h1
  nlinarith

theorem sum_odd (n : ℕ) : ∑ d ∈ Finset.range n, (2 * d + 1) = n ^ 2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- **Decomposition of polynomials on the sphere.** The restrictions to `S²` of polynomials of
degree `≤ D + 1` are exactly the spherical harmonics of degree `≤ D + 1`, and the dimensions add
up to `(D + 2)²`. -/
theorem harmUpTo_eq_polyL2 (D : ℕ) :
    harmUpTo (D + 1) = polyL2 (D + 1) ∧
      ∑ d ∈ Finset.range (D + 2), finrank ℝ (harmSpace d) = (D + 2) ^ 2 := by
  have := finiteDimensional_harmUpTo (D + 1)
  have : FiniteDimensional ℝ (polyL2 (D + 1)) := Submodule.finiteDimensional_of_le (polyL2_succ_le D)
  have h1 := Submodule.finrank_mono (harmUpTo_le_polyL2 (D + 1))
  have h2 := finrank_polyL2_le D
  have h3 : (D + 2) ^ 2 ≤ ∑ d ∈ Finset.range (D + 2), finrank ℝ (harmSpace d) := by
    rw [← sum_odd]
    exact Finset.sum_le_sum fun d _ => two_mul_add_one_le_finrank_harmSpace d
  rw [finrank_harmUpTo, show D + 1 + 1 = D + 2 by ring] at h1
  refine ⟨Submodule.eq_of_le_of_finrank_le (harmUpTo_le_polyL2 _) ?_, by omega⟩
  rw [finrank_harmUpTo, show D + 1 + 1 = D + 2 by ring]
  omega

/-- **Dimension of the solid harmonics.** `dim harmSpace d = 2d + 1`. -/
theorem finrank_harmSpace (d : ℕ) : finrank ℝ (harmSpace d) = 2 * d + 1 := by
  have h := (harmUpTo_eq_polyL2 d).2
  rw [← sum_odd] at h
  have := (Finset.sum_eq_sum_iff_of_le (fun k _ => two_mul_add_one_le_finrank_harmSpace k)).1 h.symm
  exact (this d (Finset.mem_range.2 (by omega))).symm

theorem finrank_harmL2 (d : ℕ) : finrank ℝ (harmL2 d) = 2 * d + 1 := by
  rw [finrank_harmL2_eq, finrank_harmSpace]

/-! ## Density -/

theorem separatesPoints_sphRestrict : sphRestrict.range.SeparatesPoints := by
  intro ω ω' hne
  obtain ⟨i, hi⟩ : ∃ i, (ω : Phys) i ≠ (ω' : Phys) i := by
    by_contra h
    exact hne (Subtype.ext (PiLp.ext fun i => not_not.1 fun hi => h ⟨i, hi⟩))
  refine ⟨_, ⟨sphCoord i, ⟨X i, by simp [sphRestrict]⟩, rfl⟩, ?_⟩
  simpa [sphCoord] using hi

/-- Restrictions of polynomials are dense in `L²(S²)` (Stone–Weierstrass). -/
theorem topologicalClosure_range_sphL2 : (LinearMap.range sphL2).topologicalClosure = ⊤ := by
  have hA := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _
    separatesPoints_sphRestrict
  have hB : (Subalgebra.toSubmodule sphRestrict.range).topologicalClosure = ⊤ := by
    rw [eq_top_iff]
    intro f _
    have hf : f ∈ sphRestrict.range.topologicalClosure := by rw [hA]; trivial
    rw [← SetLike.mem_coe, Subalgebra.topologicalClosure_coe] at hf
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    exact hf
  have h := (ContinuousMap.toLp_denseRange ℝ sphMeasure ℝ (p := 2) (by norm_num)).topologicalClosure_map_submodule hB
  convert h using 2
  rw [sphL2, LinearMap.range_comp]
  rfl

theorem range_sphL2_le {K : Submodule ℝ (Lp ℝ 2 sphMeasure)} (hK : ∀ d, harmL2 d ≤ K) :
    LinearMap.range sphL2 ≤ K := by
  have hup : ∀ D, harmUpTo D ≤ K := fun D => by
    induction D with
    | zero => exact hK 0
    | succ D ih => exact sup_le ih (hK _)
  rintro _ ⟨p, rfl⟩
  have hp : sphL2 p ∈ polyL2 (p.totalDegree + 1) :=
    Submodule.mem_map_of_mem ((mem_restrictTotalDegree _ _ _).2 (Nat.le_succ _))
  rw [← (harmUpTo_eq_polyL2 _).1] at hp
  exact hup _ hp

/-! ## The orthonormal family `sphHarm` and the Hilbert basis of `L²(S²)` -/

/-- An orthonormal basis of the degree-`d` harmonics in `L²(S²)`, indexed by `Fin (2d+1)`. -/
def harmBasis (d : ℕ) : OrthonormalBasis (Fin (2 * d + 1)) ℝ (harmL2 d) :=
  (stdOrthonormalBasis ℝ (harmL2 d)).reindex (finCongr (finrank_harmL2 d))

/-- The `i`-th spherical harmonic of degree `d`, as an element of `L²(S²)`. -/
def sphHarmLp (d : ℕ) (i : Fin (2 * d + 1)) : Lp ℝ 2 sphMeasure := harmBasis d i

theorem sphHarmLp_mem (d : ℕ) (i : Fin (2 * d + 1)) : sphHarmLp d i ∈ harmL2 d :=
  (harmBasis d i).2

/-- The solid harmonic (homogeneous harmonic polynomial) behind `sphHarmLp d i`. -/
def sphHarmPoly (d : ℕ) (i : Fin (2 * d + 1)) : Poly3 :=
  (Submodule.mem_map.1 (sphHarmLp_mem d i)).choose

theorem sphHarmPoly_mem (d : ℕ) (i : Fin (2 * d + 1)) : sphHarmPoly d i ∈ harmSpace d :=
  (Submodule.mem_map.1 (sphHarmLp_mem d i)).choose_spec.1

theorem sphL2_sphHarmPoly (d : ℕ) (i : Fin (2 * d + 1)) :
    sphL2 (sphHarmPoly d i) = sphHarmLp d i :=
  (Submodule.mem_map.1 (sphHarmLp_mem d i)).choose_spec.2

/-- **Real spherical harmonics.** `sphHarm d i : ℝ³ → ℝ`, `i < 2d + 1`, is a homogeneous harmonic
polynomial of degree `d` (`isHomogeneous_sphHarmPoly`, `polyLap_sphHarmPoly`); the family is
orthonormal in `L²(S², σ)` (`integral_sphHarm_mul`) and complete (`sphHarmBasis`). -/
def sphHarm (d : ℕ) (i : Fin (2 * d + 1)) : Phys → ℝ := peval (sphHarmPoly d i)

theorem isHomogeneous_sphHarmPoly (d : ℕ) (i : Fin (2 * d + 1)) :
    (sphHarmPoly d i).IsHomogeneous d :=
  (mem_harmSpace.1 (sphHarmPoly_mem d i)).1

theorem polyLap_sphHarmPoly (d : ℕ) (i : Fin (2 * d + 1)) : polyLap (sphHarmPoly d i) = 0 :=
  (mem_harmSpace.1 (sphHarmPoly_mem d i)).2

theorem sphHarm_smul (d : ℕ) (i : Fin (2 * d + 1)) (c : ℝ) (x : Phys) :
    sphHarm d i (c • x) = c ^ d * sphHarm d i x :=
  peval_smul (isHomogeneous_sphHarmPoly d i) c x

theorem continuous_sphHarm (d : ℕ) (i : Fin (2 * d + 1)) : Continuous (sphHarm d i) :=
  continuous_peval _

/-- `sphHarmLp d i` is the class of the restriction of `sphHarm d i` to the sphere. -/
theorem sphHarmLp_ae (d : ℕ) (i : Fin (2 * d + 1)) :
    sphHarmLp d i =ᵐ[sphMeasure] fun ω => sphHarm d i ω := by
  rw [← sphL2_sphHarmPoly, sphL2_apply]
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (μ := sphMeasure)
    (sphRestrict (sphHarmPoly d i))] with ω hω
  rw [hω, sphRestrict_apply]
  rfl

/-- Index set of all spherical harmonics: a degree `d` and `i < 2d + 1`. -/
abbrev SphIdx := Σ d : ℕ, Fin (2 * d + 1)

/-- All spherical harmonics, as elements of `L²(S²)`. -/
def sphHarmFamily (k : SphIdx) : Lp ℝ 2 sphMeasure := sphHarmLp k.1 k.2

/-- **Orthonormality.** -/
theorem orthonormal_sphHarm : Orthonormal ℝ sphHarmFamily := by
  rw [orthonormal_iff_ite]
  rintro ⟨d, i⟩ ⟨e, j⟩
  by_cases hde : d = e
  · subst hde
    have h := (harmBasis d).orthonormal
    rw [orthonormal_iff_ite] at h
    simp only [sphHarmFamily, sphHarmLp]
    rw [← Submodule.coe_inner, h i j]
    simp
  · have h := harmL2_isOrtho hde
    rw [Submodule.isOrtho_iff_inner_eq] at h
    split_ifs with h'
    · exact absurd (congrArg Sigma.fst h') hde
    · exact h _ (sphHarmLp_mem d i) _ (sphHarmLp_mem e j)

/-- **Orthonormality, integral form.**
`∫_{S²} Y_{d,i} Y_{e,j} dσ = δ_{(d,i),(e,j)}`. -/
theorem integral_sphHarm_mul (d : ℕ) (i : Fin (2 * d + 1)) (e : ℕ) (j : Fin (2 * e + 1)) :
    ∫ ω, sphHarm d i ω * sphHarm e j ω ∂sphMeasure =
      if (⟨d, i⟩ : SphIdx) = ⟨e, j⟩ then 1 else 0 := by
  rw [sphHarm, sphHarm, ← inner_sphL2, sphL2_sphHarmPoly, sphL2_sphHarmPoly]
  exact orthonormal_iff_ite.1 orthonormal_sphHarm ⟨d, i⟩ ⟨e, j⟩

theorem harmL2_le_span (d : ℕ) : harmL2 d ≤ Submodule.span ℝ (range sphHarmFamily) := by
  intro x hx
  have h := (harmBasis d).sum_repr ⟨x, hx⟩
  have hx' : x = ∑ i, ((harmBasis d).repr ⟨x, hx⟩) i • sphHarmFamily ⟨d, i⟩ := by
    have := congrArg Subtype.val h
    simpa [sphHarmFamily, sphHarmLp] using this.symm
  rw [hx']
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨d, i⟩, rfl⟩)

/-- **Completeness.** The span of all spherical harmonics is dense in `L²(S²)`. -/
theorem span_sphHarm_dense :
    ⊤ ≤ (Submodule.span ℝ (range sphHarmFamily)).topologicalClosure := by
  rw [← topologicalClosure_range_sphL2]
  exact Submodule.topologicalClosure_mono (range_sphL2_le harmL2_le_span)

/-- **The spherical harmonics form a Hilbert basis of `L²(S², σ)`.** -/
def sphHarmBasis : HilbertBasis SphIdx ℝ (Lp ℝ 2 sphMeasure) :=
  HilbertBasis.mk orthonormal_sphHarm span_sphHarm_dense

theorem coe_sphHarmBasis : ⇑sphHarmBasis = sphHarmFamily :=
  HilbertBasis.coe_mk _ _

end ThermalCrystals.Ground
