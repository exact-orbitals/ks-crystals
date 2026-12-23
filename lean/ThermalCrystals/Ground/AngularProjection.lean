module

public import ThermalCrystals.Ground.SphericalHarmonicComplete
public import Common.Analysis.PolarCoordinates
public import ThermalCrystals.Ground.ColumnHardy
public import ThermalCrystals.EuclideanCalculus
public import ThermalCrystals.HilbertBasisSums

/-!
# Degree projections on `L²(ℝ³; H)`

For a complex Hilbert space `H`:

* `angCoeff k u r = ∫_{S²} Y_k(ω) u(rω) dσ`: the angular coefficient of `u : ℝ³ → H` on the sphere
  of radius `r`, for the spherical harmonic `Y_k = sphHarm k.1 k.2`;
* `partialWave d u x = ∑_{i < 2d+1} Y_{d,i}(x̂) · angCoeff ⟨d,i⟩ u |x|`: the degree-`d` part (P_d u)(x);
* `angularProj d : Lp H 2 volume →L[ℂ] Lp H 2 volume`, the class of `partialWave d`;
* `angularTail k = 1 - ∑_{d<k} angularProj d` (E_k).

Polar toolkit: `lintegral_polar_radial` (Tonelli in `r` then `ω`), `ae_sphere_of_ae` (null sets on
`ℝ³` are null on almost every sphere), `ae_of_ae_radius` (a property of `|x|` holding for almost
every radius holds almost everywhere). Sphere tools: `bessel_sphere` (Bessel's inequality for
`H`-valued functions on `S²` against the spherical harmonics). -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Module Topology
open scoped ENNReal InnerProductSpace

namespace ThermalCrystals.Ground

/-! ## Polar coordinates -/

/-- **Polar coordinates, radius outside.** For measurable `G ≥ 0`,
`∫⁻ G = ∫⁻_{r>0} r² ∫⁻_{S²} G(rω) dσ dr`. -/
theorem lintegral_polar_radial {G : Phys → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, G x = ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ 2) * ∫⁻ ω, G (r • (ω : Phys)) ∂sphMeasure := by
  have h := RealAnalysis.PolarCoordinates.lintegral_polar 0 hG
  simp only [RealAnalysis.PolarCoordinates.ray, zero_add] at h
  rw [h, lintegral_lintegral_swap]
  · refine lintegral_congr fun r => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ω => ?_
    rw [mul_comm]
  · refine (Measurable.aemeasurable ?_)
    refine (hG.comp ?_).mul ?_
    · exact (measurable_snd.smul (measurable_subtype_coe.comp measurable_fst))
    · exact ENNReal.measurable_ofReal.comp ((measurable_snd).pow_const 2)

/-- Null sets of `ℝ³` meet almost every sphere in a null set. -/
theorem ae_sphere_of_ae {P : Phys → Prop} (hP : ∀ᵐ x ∂(volume : Measure Phys), P x) :
    ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), ∀ᵐ (ω : sphere (0 : Phys) 1) ∂sphMeasure,
      P (r • (ω : Phys)) := by
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hP)
  have hG : Measurable (N.indicator (1 : Phys → ℝ≥0∞)) := measurable_one.indicator hNm
  have h0 : ∫⁻ x, N.indicator 1 x = 0 := by rw [lintegral_indicator_one hNm, hN0]
  rw [lintegral_polar_radial hG] at h0
  have hmeas : Measurable fun r : ℝ => ENNReal.ofReal (r ^ 2) *
      ∫⁻ ω, N.indicator (1 : Phys → ℝ≥0∞) (r • (ω : Phys)) ∂sphMeasure := by
    refine (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)).mul ?_
    exact (hG.comp (measurable_fst.smul (measurable_subtype_coe.comp measurable_snd))).lintegral_prod_right'
  have hae := (lintegral_eq_zero_iff' hmeas.aemeasurable).1 h0
  have hpos : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), 0 < r := ae_restrict_mem measurableSet_Ioi
  filter_upwards [hae, hpos] with r hr hr0
  have hr2 : ENNReal.ofReal (r ^ 2) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have hint : ∫⁻ ω, N.indicator (1 : Phys → ℝ≥0∞) (r • (ω : Phys)) ∂sphMeasure = 0 := by
    have := hr
    simp only [Pi.zero_apply, mul_eq_zero, hr2, false_or] at this
    exact this
  have hm' : Measurable fun ω : sphere (0 : Phys) 1 => N.indicator (1 : Phys → ℝ≥0∞) (r • (ω : Phys)) :=
    hG.comp (measurable_subtype_coe.const_smul r)
  have := (lintegral_eq_zero_iff hm').1 hint
  filter_upwards [this] with ω hω
  by_contra hne
  have : r • (ω : Phys) ∈ N := hNsub hne
  simp [indicator_of_mem this] at hω

/-- A property of the radius that holds for almost every `r > 0` holds at `|x|` for almost
every `x ∈ ℝ³`. -/
theorem ae_of_ae_radius {Q : ℝ → Prop}
    (hQ : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), Q r) : ∀ᵐ x ∂(volume : Measure Phys), Q ‖x‖ := by
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hQ)
  let M : Set Phys := (fun x : Phys => ‖x‖) ⁻¹' N
  have hMm : MeasurableSet M := measurable_norm hNm
  have hG : Measurable (M.indicator (1 : Phys → ℝ≥0∞)) := measurable_one.indicator hMm
  have hM0 : volume M = 0 := by
    rw [← lintegral_indicator_one hMm, lintegral_polar_radial hG]
    have hz : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), ENNReal.ofReal (r ^ 2) *
        ∫⁻ ω, M.indicator (1 : Phys → ℝ≥0∞) (r • (ω : Phys)) ∂sphMeasure = 0 := by
      have hNr : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), r ∉ N := by
        rw [ae_iff]
        simpa using hN0
      filter_upwards [hNr, ae_restrict_mem measurableSet_Ioi] with r hr hr0
      have : ∀ ω : sphere (0 : Phys) 1, M.indicator (1 : Phys → ℝ≥0∞) (r • (ω : Phys)) = 0 := by
        intro ω
        refine indicator_of_notMem ?_ _
        change ‖r • (ω : Phys)‖ ∉ N
        rwa [norm_smul, Real.norm_eq_abs, abs_of_pos hr0, norm_eq_of_mem_sphere ω, mul_one]
      simp [this]
    rw [lintegral_congr_ae hz, lintegral_zero]
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) hM0
  exact hNsub hx

/-! ## Spherical harmonics on the sphere -/

/-- The spherical harmonic with index `k`. -/
abbrev Yk (k : SphIdx) : Phys → ℝ := sphHarm k.1 k.2

theorem integral_Yk_mul (k l : SphIdx) :
    ∫ ω, Yk k ω * Yk l ω ∂sphMeasure = if k = l then 1 else 0 :=
  integral_sphHarm_mul k.1 k.2 l.1 l.2

theorem continuous_Yk (k : SphIdx) : Continuous (Yk k) := continuous_sphHarm _ _

theorem continuous_Yk_sphere (k : SphIdx) :
    Continuous fun u : sphere (0 : Phys) 1 => Yk k u :=
  (continuous_Yk k).comp continuous_subtype_val

/-- A spherical harmonic is bounded on the unit sphere. -/
theorem exists_bound_Yk (k : SphIdx) : ∃ C, ∀ ω : sphere (0 : Phys) 1, |Yk k ω| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : Phys) 1).exists_bound_of_continuousOn
    (continuous_Yk k).continuousOn
  exact ⟨C, fun ω => by simpa using hC ω ω.2⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## Bessel's inequality on the sphere -/

omit [CompleteSpace H] in
/-- The `L²(S²; H)` class of `ω ↦ Y_k(ω) a`. -/
theorem memLp_Yk_smul (k : SphIdx) (a : H) :
    MemLp (fun ω : sphere (0 : Phys) 1 => Yk k ω • a) 2 sphMeasure :=
  by
  obtain ⟨C, hC⟩ := exists_bound_Yk k
  refine MemLp.of_bound (((continuous_Yk k).comp continuous_subtype_val).smul
    continuous_const).aestronglyMeasurable (C * ‖a‖) (ae_of_all _ fun ω => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC ω) (norm_nonneg _)

omit [CompleteSpace H] in
theorem integrable_Yk_smul (k : SphIdx) {f : sphere (0 : Phys) 1 → H} (hf : Integrable f sphMeasure) :
    Integrable (fun ω : sphere (0 : Phys) 1 => Yk k ω • f ω) sphMeasure := by
  obtain ⟨C, hC⟩ := exists_bound_Yk k
  exact Integrable.bdd_smul (𝕜 := ℝ) (φ := fun ω : sphere (0 : Phys) 1 => Yk k ω) hf C
    ((continuous_Yk k).comp continuous_subtype_val).aestronglyMeasurable
    (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hC ω)

omit [CompleteSpace H] [InnerProductSpace ℂ H] in
theorem integrable_of_memLp_sphere {f : sphere (0 : Phys) 1 → H} (hf : MemLp f 2 sphMeasure) :
    Integrable f sphMeasure :=
  hf.integrable (by norm_num)

/-- The vector `Y_k ⊗ a` of `L²(S²; H)`. -/
def sphTensor (k : SphIdx) (a : H) : Lp H 2 sphMeasure := (memLp_Yk_smul k a).toLp _

omit [CompleteSpace H] in
theorem inner_ofReal_smul_left (r : ℝ) (a b : H) : ⟪r • a, b⟫_ℂ = ⟪a, r • b⟫_ℂ := by
  rw [← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]

theorem inner_sphTensor_toLp (k : SphIdx) (a : H) {f : sphere (0 : Phys) 1 → H}
    (hf : MemLp f 2 sphMeasure) :
    ⟪sphTensor k a, hf.toLp f⟫_ℂ = ⟪a, ∫ ω, Yk k ω • f ω ∂sphMeasure⟫_ℂ := by
  rw [L2.inner_def, ← integral_inner (integrable_Yk_smul k (integrable_of_memLp_sphere hf))]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_Yk_smul k a).coeFn_toLp, hf.coeFn_toLp] with ω h1 h2
  simp only [sphTensor, h1, h2]
  exact inner_ofReal_smul_left _ _ _

omit [CompleteSpace H] in
theorem inner_sphTensor (k l : SphIdx) (a b : H) :
    ⟪sphTensor k a, sphTensor l b⟫_ℂ = (if k = l then 1 else 0) * ⟪a, b⟫_ℂ := by
  rw [L2.inner_def]
  have h : ∀ᵐ ω ∂sphMeasure, ⟪(sphTensor k a : sphere (0 : Phys) 1 → H) ω,
      (sphTensor l b : sphere (0 : Phys) 1 → H) ω⟫_ℂ = ((Yk k ω * Yk l ω : ℝ) : ℂ) * ⟪a, b⟫_ℂ := by
    filter_upwards [(memLp_Yk_smul k a).coeFn_toLp, (memLp_Yk_smul l b).coeFn_toLp] with ω h1 h2
    simp only [sphTensor, h1, h2]
    rw [← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal]
    push_cast
    ring
  rw [integral_congr_ae h, integral_mul_const, integral_complex_ofReal, integral_Yk_mul]
  split_ifs <;> simp

/-- **Bessel's inequality on `S²`** for `H`-valued functions:
`∑_{k ∈ s} ‖∫ Y_k f dσ‖² ≤ ∫ ‖f‖² dσ`. -/
theorem bessel_sphere (s : Finset SphIdx) {f : sphere (0 : Phys) 1 → H}
    (hf : MemLp f 2 sphMeasure) :
    ∑ k ∈ s, ‖∫ ω, Yk k ω • f ω ∂sphMeasure‖ ^ 2 ≤ ‖hf.toLp f‖ ^ 2 := by
  set a : SphIdx → H := fun k => ∫ ω, Yk k ω • f ω ∂sphMeasure with ha
  set A : ℝ := ∑ k ∈ s, ‖a k‖ ^ 2
  set G : Lp H 2 sphMeasure := ∑ k ∈ s, sphTensor k (a k)
  have hGF : ⟪G, hf.toLp f⟫_ℂ = (A : ℂ) := by
    simp only [G, sum_inner, inner_sphTensor_toLp, A]
    push_cast
    exact Finset.sum_congr rfl fun k _ => inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (a k)
  have hGG : ‖G‖ ^ 2 = A := by
    have h : ⟪G, G⟫_ℂ = (A : ℂ) := by
      simp only [G, sum_inner, inner_sum, inner_sphTensor, A]
      push_cast
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.sum_eq_single k (fun l _ hl => by simp [hl]) (fun h => absurd hk h)]
      simp [inner_self_eq_norm_sq_to_K]
    have := congrArg Complex.re h
    rw [inner_self_eq_norm_sq_to_K] at this
    exact_mod_cast this
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs : A ≤ ‖G‖ * ‖hf.toLp f‖ := by
    have := re_inner_le_norm (𝕜 := ℂ) G (hf.toLp f)
    rw [hGF] at this
    simpa using this
  rw [← Real.sqrt_sq (norm_nonneg G), hGG] at hcs
  have hsq : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA
  nlinarith [Real.sqrt_nonneg A, norm_nonneg (hf.toLp f)]

/-! ## Angular coefficients and partial waves -/

omit [CompleteSpace H] in
/-- `∫⁻ ‖g‖² = ‖g‖²_{L²}` for an `L²` function. -/
theorem lintegral_enorm_sq_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → H}
    (hg : MemLp g 2 μ) : ∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ = ENNReal.ofReal (‖hg.toLp g‖ ^ 2) := by
  have hint : Integrable (fun x => ‖g x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg
  have hnorm : ‖hg.toLp g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ := by
    have h := congrArg Complex.re (L2.inner_def (𝕜 := ℂ) (hg.toLp g) (hg.toLp g))
    rw [inner_self_eq_norm_sq_to_K] at h
    have h2 : (∫ x, ⟪(hg.toLp g : α → H) x, (hg.toLp g : α → H) x⟫_ℂ ∂μ) =
        ((∫ x, ‖g x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae ?_
      filter_upwards [hg.coeFn_toLp] with x hx
      rw [hx, inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    rw [h2] at h
    exact_mod_cast h
  rw [hnorm, ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => sq_nonneg _)]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The angular coefficient `∫_{S²} Y_k(ω) u(rω) dσ(ω)` of `u` on the sphere of radius `r`. -/
def angCoeff (k : SphIdx) (u : Phys → H) (r : ℝ) : H :=
  ∫ ω : sphere (0 : Phys) 1, Yk k ω • u (r • (ω : Phys)) ∂sphMeasure

/-- **The degree-`d` partial wave** `(P_d u)(x) = ∑_i Y_{d,i}(x̂) ∫_{S²} Y_{d,i}(ω) u(|x|ω) dσ`. -/
def partialWave (d : ℕ) (u : Phys → H) (x : Phys) : H :=
  ∑ i : Fin (2 * d + 1), Yk ⟨d, i⟩ (‖x‖⁻¹ • x) • angCoeff ⟨d, i⟩ u ‖x‖

omit [CompleteSpace H] in
theorem partialWave_smul_sphere (d : ℕ) (u : Phys → H) {r : ℝ} (hr : 0 < r)
    (ω : sphere (0 : Phys) 1) :
    partialWave d u (r • (ω : Phys)) = ∑ i : Fin (2 * d + 1), Yk ⟨d, i⟩ ω • angCoeff ⟨d, i⟩ u r := by
  have hn : ‖r • (ω : Phys)‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_eq_of_mem_sphere ω, mul_one]
  simp only [partialWave, hn, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

omit [CompleteSpace H] in
theorem integrable_Yk_mul_Yk_smul (k l : SphIdx) (a : H) :
    Integrable (fun ω : sphere (0 : Phys) 1 => Yk k ω • Yk l ω • a) sphMeasure := by
  have hc : Continuous fun ω : sphere (0 : Phys) 1 => Yk k ω • Yk l ω • a :=
    ((continuous_Yk k).comp continuous_subtype_val).smul
      (((continuous_Yk l).comp continuous_subtype_val).smul continuous_const)
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Angular coefficients of a finite combination of spherical harmonics. -/
theorem integral_Yk_smul_sum (k : SphIdx) (d : ℕ) (a : Fin (2 * d + 1) → H) :
    ∫ ω : sphere (0 : Phys) 1, Yk k ω • ∑ i, Yk ⟨d, i⟩ ω • a i ∂sphMeasure =
      if h : k.1 = d then a (Fin.cast (by rw [h]) k.2) else 0 := by
  simp_rw [Finset.smul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_Yk_mul_Yk_smul _ _ _]
  have hi (i : Fin (2 * d + 1)) : ∫ ω : sphere (0 : Phys) 1, Yk k ω • Yk ⟨d, i⟩ ω • a i ∂sphMeasure =
      (if k = ⟨d, i⟩ then (1 : ℝ) else 0) • a i := by
    simp_rw [smul_smul]
    rw [integral_smul_const, integral_Yk_mul]
  simp_rw [hi]
  obtain ⟨e, j⟩ := k
  by_cases hed : e = d
  · subst hed
    simp only [dite_true, Fin.cast_eq_self]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Ne.symm hij]
    · simp
  · simp only [hed, dite_false]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : (⟨e, j⟩ : SphIdx) ≠ ⟨d, i⟩ := fun h => hed (congrArg Sigma.fst h)
    simp [this]

/-- **`P_e P_d = δ_{ed} P_d` at the level of coefficients.** -/
theorem angCoeff_partialWave (k : SphIdx) (d : ℕ) (u : Phys → H) {r : ℝ} (hr : 0 < r) :
    angCoeff k (partialWave d u) r = if k.1 = d then angCoeff k u r else 0 := by
  unfold angCoeff
  simp_rw [partialWave_smul_sphere d u hr]
  rw [integral_Yk_smul_sum]
  obtain ⟨e, j⟩ := k
  by_cases hed : e = d
  · subst hed
    simp [angCoeff]
  · simp [hed]

theorem partialWave_partialWave (d e : ℕ) (u : Phys → H) {x : Phys} (hx : x ≠ 0) :
    partialWave e (partialWave d u) x = if e = d then partialWave d u x else 0 := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  show ∑ i : Fin (2 * e + 1), Yk ⟨e, i⟩ (‖x‖⁻¹ • x) • angCoeff ⟨e, i⟩ (partialWave d u) ‖x‖ = _
  simp_rw [angCoeff_partialWave _ d u hr]
  by_cases hed : e = d
  · subst hed
    simp [partialWave]
  · simp [hed]

/-! ## Measurability and the `L²` bound -/

omit [CompleteSpace H] in
theorem measurable_smul_sphere : Measurable fun p : ℝ × sphere (0 : Phys) 1 => p.1 • (p.2 : Phys) :=
  measurable_fst.smul (measurable_subtype_coe.comp measurable_snd)

omit [CompleteSpace H] in
theorem stronglyMeasurable_angCoeff (k : SphIdx) {u : Phys → H} (hu : StronglyMeasurable u) :
    StronglyMeasurable (angCoeff k u) := by
  have hF : StronglyMeasurable fun p : ℝ × sphere (0 : Phys) 1 => Yk k p.2 • u (p.1 • (p.2 : Phys)) :=
    (((continuous_Yk k).comp (continuous_subtype_val.comp continuous_snd)).stronglyMeasurable).smul
      (hu.comp_measurable measurable_smul_sphere)
  exact hF.integral_prod_right'

theorem measurable_unitDir : Measurable fun x : Phys => ‖x‖⁻¹ • x :=
  (measurable_norm.inv).smul measurable_id

omit [CompleteSpace H] in
theorem stronglyMeasurable_partialWave (d : ℕ) {u : Phys → H} (hu : StronglyMeasurable u) :
    StronglyMeasurable (partialWave d u) := by
  unfold partialWave
  refine Finset.stronglyMeasurable_fun_sum _ fun i _ => ?_
  exact ((continuous_Yk _).measurable.comp measurable_unitDir).stronglyMeasurable.smul
    ((stronglyMeasurable_angCoeff _ hu).comp_measurable measurable_norm)

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
/-- Almost every sphere slice of an `L²` function is `L²` on the sphere. -/
theorem ae_memLp_sphereSlice {u : Phys → H} (hu : StronglyMeasurable u)
    (hfin : ∫⁻ x, ‖u x‖ₑ ^ 2 < ∞) :
    ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
      MemLp (fun ω : sphere (0 : Phys) 1 => u (r • (ω : Phys))) 2 sphMeasure := by
  have hG : Measurable fun x => ‖u x‖ₑ ^ 2 := hu.eNorm.pow_const 2
  rw [lintegral_polar_radial hG] at hfin
  have hmeas : Measurable fun r : ℝ => ENNReal.ofReal (r ^ 2) *
      ∫⁻ ω : sphere (0 : Phys) 1, ‖u (r • (ω : Phys))‖ₑ ^ 2 ∂sphMeasure :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)).mul
      ((hG.comp measurable_smul_sphere).lintegral_prod_right')
  filter_upwards [ae_lt_top' hmeas.aemeasurable hfin.ne, ae_restrict_mem measurableSet_Ioi]
    with r hr hr0
  have hr2 : ENNReal.ofReal (r ^ 2) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact pow_pos hr0 2
  have hI : ∫⁻ ω : sphere (0 : Phys) 1, ‖u (r • (ω : Phys))‖ₑ ^ 2 ∂sphMeasure < ∞ := by
    by_contra h
    rw [not_lt, top_le_iff] at h
    rw [h, ENNReal.mul_top hr2] at hr
    exact lt_irrefl _ hr
  exact (memLp_two_iff_lintegral (hu.comp_measurable
    (measurable_subtype_coe.const_smul r)).aestronglyMeasurable).2 hI

omit [CompleteSpace H] in
/-- `∫_{S²} ‖∑ᵢ Y_{d,i} aᵢ‖² dσ = ∑ᵢ ‖aᵢ‖²`. -/
theorem integral_norm_sq_sum_Yk (d : ℕ) (a : Fin (2 * d + 1) → H) :
    ∫ ω : sphere (0 : Phys) 1, ‖∑ i, Yk ⟨d, i⟩ ω • a i‖ ^ 2 ∂sphMeasure = ∑ i, ‖a i‖ ^ 2 := by
  have hpt (ω : sphere (0 : Phys) 1) : ‖∑ i, Yk ⟨d, i⟩ ω • a i‖ ^ 2 =
      ∑ i, ∑ j, (Yk ⟨d, i⟩ ω * Yk ⟨d, j⟩ ω) * (⟪a i, a j⟫_ℂ).re := by
    rw [@norm_sq_eq_re_inner ℂ, sum_inner, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul]
    simp
  simp_rw [hpt]
  have hint (i j : Fin (2 * d + 1)) : Integrable (fun ω : sphere (0 : Phys) 1 =>
      (Yk ⟨d, i⟩ ω * Yk ⟨d, j⟩ ω) * (⟪a i, a j⟫_ℂ).re) sphMeasure :=
    (((((continuous_Yk _).comp continuous_subtype_val).mul
      ((continuous_Yk _).comp continuous_subtype_val)).mul continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint i j]
  simp_rw [integral_mul_const, integral_Yk_mul]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (fun h => absurd (Finset.mem_univ i) h)]
  simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]

omit [CompleteSpace H] in
theorem lintegral_enorm_sq_sum_Yk (d : ℕ) (a : Fin (2 * d + 1) → H) :
    ∫⁻ ω : sphere (0 : Phys) 1, ‖∑ i, Yk ⟨d, i⟩ ω • a i‖ₑ ^ 2 ∂sphMeasure =
      ENNReal.ofReal (∑ i, ‖a i‖ ^ 2) := by
  have hc : Continuous fun ω : sphere (0 : Phys) 1 => ‖∑ i, Yk ⟨d, i⟩ ω • a i‖ ^ 2 :=
    (continuous_finsetSum _ fun i _ =>
      ((continuous_Yk _).comp continuous_subtype_val).smul continuous_const).norm.pow 2
  rw [← integral_norm_sq_sum_Yk, ofReal_integral_eq_lintegral_ofReal
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (ae_of_all _ fun _ => sq_nonneg _)]
  refine lintegral_congr fun ω => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- **`P_d` is an `L²` contraction**: `∫ ‖P_d u‖² ≤ ∫ ‖u‖²`, by Bessel on every sphere. -/
theorem lintegral_partialWave_le (d : ℕ) {u : Phys → H} (hu : StronglyMeasurable u) :
    ∫⁻ x, ‖partialWave d u x‖ₑ ^ 2 ≤ ∫⁻ x, ‖u x‖ₑ ^ 2 := by
  by_cases hfin : ∫⁻ x, ‖u x‖ₑ ^ 2 < ∞
  swap
  · rw [not_lt, top_le_iff] at hfin
    rw [hfin]
    exact le_top
  have hG : Measurable fun x => ‖u x‖ₑ ^ 2 := hu.eNorm.pow_const 2
  have hP : Measurable fun x => ‖partialWave d u x‖ₑ ^ 2 :=
    (stronglyMeasurable_partialWave d hu).eNorm.pow_const 2
  rw [lintegral_polar_radial hG, lintegral_polar_radial hP]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_memLp_sphereSlice hu hfin, ae_restrict_mem measurableSet_Ioi] with r hr hr0
  refine mul_le_mul' le_rfl ?_
  simp_rw [partialWave_smul_sphere d u hr0]
  rw [lintegral_enorm_sq_sum_Yk, lintegral_enorm_sq_eq hr]
  refine ENNReal.ofReal_le_ofReal ?_
  have hb := bessel_sphere ((Finset.univ : Finset (Fin (2 * d + 1))).map
    ⟨fun i => (⟨d, i⟩ : SphIdx), fun i j h => by simpa using h⟩) hr
  rw [Finset.sum_map] at hb
  exact hb

/-! ## Linearity and almost-everywhere congruence -/

omit [CompleteSpace H] in
theorem angCoeff_smul (k : SphIdx) (c : ℂ) (u : Phys → H) (r : ℝ) :
    angCoeff k (fun x => c • u x) r = c • angCoeff k u r := by
  unfold angCoeff
  rw [← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only
  rw [smul_comm]

omit [CompleteSpace H] in
theorem angCoeff_add (k : SphIdx) {u v : Phys → H} {r : ℝ}
    (hu : Integrable (fun ω : sphere (0 : Phys) 1 => u (r • (ω : Phys))) sphMeasure)
    (hv : Integrable (fun ω : sphere (0 : Phys) 1 => v (r • (ω : Phys))) sphMeasure) :
    angCoeff k (fun x => u x + v x) r = angCoeff k u r + angCoeff k v r := by
  unfold angCoeff
  rw [← integral_add (integrable_Yk_smul k hu) (integrable_Yk_smul k hv)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [smul_add]

omit [CompleteSpace H] in
/-- `P_d` respects almost-everywhere equality. -/
theorem partialWave_congr_ae (d : ℕ) {u v : Phys → H} (h : u =ᵐ[volume] v) :
    partialWave d u =ᵐ[volume] partialWave d v := by
  have hr : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), ∀ i : Fin (2 * d + 1),
      angCoeff ⟨d, i⟩ u r = angCoeff ⟨d, i⟩ v r := by
    filter_upwards [ae_sphere_of_ae h] with r hr i
    exact integral_congr_ae (hr.mono fun ω hω => by simp only [hω])
  filter_upwards [ae_of_ae_radius hr] with x hx
  simp only [partialWave, hx]

omit [CompleteSpace H] in
/-- `P_d` is additive almost everywhere on `L²`. -/
theorem partialWave_add_ae (d : ℕ) {u v : Phys → H} (hu : StronglyMeasurable u)
    (hv : StronglyMeasurable v) (hu2 : MemLp u 2 volume) (hv2 : MemLp v 2 volume) :
    partialWave d (fun x => u x + v x) =ᵐ[volume]
      fun x => partialWave d u x + partialWave d v x := by
  have hu' := ae_memLp_sphereSlice hu ((memLp_two_iff_lintegral hu.aestronglyMeasurable).1 hu2)
  have hv' := ae_memLp_sphereSlice hv ((memLp_two_iff_lintegral hv.aestronglyMeasurable).1 hv2)
  have hr : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), ∀ i : Fin (2 * d + 1),
      angCoeff ⟨d, i⟩ (fun x => u x + v x) r = angCoeff ⟨d, i⟩ u r + angCoeff ⟨d, i⟩ v r := by
    filter_upwards [hu', hv'] with r h1 h2 i
    exact angCoeff_add _ (integrable_of_memLp_sphere h1) (integrable_of_memLp_sphere h2)
  filter_upwards [ae_of_ae_radius hr] with x hx
  simp only [partialWave, hx, smul_add, Finset.sum_add_distrib]

omit [CompleteSpace H] in
theorem partialWave_smul (d : ℕ) (c : ℂ) (u : Phys → H) :
    partialWave d (fun x => c • u x) = fun x => c • partialWave d u x := by
  funext x
  simp only [partialWave, angCoeff_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_comm]

/-! ## The degree projection on `L²(ℝ³; H)` -/

theorem memLp_partialWave (d : ℕ) {u : Phys → H} (hu : StronglyMeasurable u)
    (hu2 : MemLp u 2 volume) : MemLp (partialWave d u) 2 volume :=
  (memLp_two_iff_lintegral (stronglyMeasurable_partialWave d hu).aestronglyMeasurable).2
    ((lintegral_partialWave_le d hu).trans_lt
      ((memLp_two_iff_lintegral hu.aestronglyMeasurable).1 hu2))

theorem memLp_partialWave_Lp (d : ℕ) (u : Lp H 2 (volume : Measure Phys)) :
    MemLp (partialWave d u) 2 volume :=
  memLp_partialWave d (Lp.stronglyMeasurable u) (Lp.memLp u)

/-- `P_d` as a linear map on `L²(ℝ³; H)`. -/
def angularProjₗ (d : ℕ) : Lp H 2 (volume : Measure Phys) →ₗ[ℂ] Lp H 2 (volume : Measure Phys) where
  toFun u := (memLp_partialWave_Lp d u).toLp _
  map_add' u v := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    have h1 : partialWave d (⇑(u + v)) =ᵐ[volume] partialWave d (fun x => u x + v x) :=
      partialWave_congr_ae d (Lp.coeFn_add u v)
    filter_upwards [h1, partialWave_add_ae d (Lp.stronglyMeasurable u) (Lp.stronglyMeasurable v)
      (Lp.memLp u) (Lp.memLp v)] with x hx hy
    rw [hx, hy]
    rfl
  map_smul' c u := by
    rw [← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ?_
    have h1 : partialWave d (⇑(c • u)) =ᵐ[volume] partialWave d (fun x => c • u x) :=
      partialWave_congr_ae d (Lp.coeFn_smul c u)
    filter_upwards [h1] with x hx
    rw [hx, partialWave_smul]
    rfl

theorem angularProjₗ_norm_le (d : ℕ) (u : Lp H 2 (volume : Measure Phys)) :
    ‖angularProjₗ d u‖ ≤ 1 * ‖u‖ := by
  rw [one_mul]
  have h1 := lintegral_enorm_sq_eq (memLp_partialWave_Lp d u)
  have h2 := lintegral_enorm_sq_eq (Lp.memLp u)
  rw [Lp.toLp_coeFn] at h2
  have hle := lintegral_partialWave_le d (Lp.stronglyMeasurable u)
  rw [h1, h2] at hle
  have := (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).1 hle
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this

/-- **The degree-`d` angular projection** `P_d` on `L²(ℝ³; H)`. -/
def angularProj (d : ℕ) : Lp H 2 (volume : Measure Phys) →L[ℂ] Lp H 2 (volume : Measure Phys) :=
  (angularProjₗ d).mkContinuous 1 (angularProjₗ_norm_le d)

/-- **Explicit formula.** `(P_d u)(x) = ∑ᵢ Y_{d,i}(x̂) ∫_{S²} Y_{d,i}(ω) u(|x|ω) dσ(ω)` a.e. -/
theorem coeFn_angularProj (d : ℕ) (u : Lp H 2 (volume : Measure Phys)) :
    angularProj d u =ᵐ[volume] partialWave d u :=
  (memLp_partialWave_Lp d u).coeFn_toLp

theorem norm_angularProj_le (d : ℕ) (u : Lp H 2 (volume : Measure Phys)) :
    ‖angularProj d u‖ ≤ ‖u‖ := by
  have h := angularProjₗ_norm_le d u
  rw [one_mul] at h
  exact h

/-- **`P_e P_d = δ_{ed} P_d`**: the `P_d` are idempotent and mutually annihilating. -/
theorem angularProj_angularProj (d e : ℕ) (u : Lp H 2 (volume : Measure Phys)) :
    angularProj e (angularProj d u) = if e = d then angularProj d u else 0 := by
  have h1 : (angularProj e (angularProj d u) : Phys → H) =ᵐ[volume]
      partialWave e (partialWave d u) :=
    (coeFn_angularProj e _).trans (partialWave_congr_ae e (coeFn_angularProj d u))
  by_cases hed : e = d
  · subst hed
    simp only [↓reduceIte]
    refine Lp.ext (h1.trans ?_)
    filter_upwards [ae_phys_ne_zero, coeFn_angularProj e u] with x hx hx'
    rw [partialWave_partialWave _ _ _ hx, hx']
    simp only [↓reduceIte]
  · simp only [hed, ↓reduceIte]
    refine Lp.ext (h1.trans ?_)
    filter_upwards [ae_phys_ne_zero, Lp.coeFn_zero H 2 (volume : Measure Phys)] with x hx hx'
    rw [partialWave_partialWave _ _ _ hx, hx']
    simp only [hed, ↓reduceIte]
    rfl

theorem angularProj_idem (d : ℕ) (u : Lp H 2 (volume : Measure Phys)) :
    angularProj d (angularProj d u) = angularProj d u := by
  simpa using angularProj_angularProj d d u

/-- **The angular tail** `E_k = 1 - ∑_{d<k} P_d`. -/
def angularTail (k : ℕ) : Lp H 2 (volume : Measure Phys) →L[ℂ] Lp H 2 (volume : Measure Phys) :=
  1 - ∑ d ∈ Finset.range k, angularProj d

/-- `P_d E_k = 0` for `d < k`, and `P_d E_k = P_d` for `d ≥ k`. -/
theorem angularProj_angularTail (d k : ℕ) (u : Lp H 2 (volume : Measure Phys)) :
    angularProj d (angularTail k u) = if d < k then 0 else angularProj d u := by
  simp only [angularTail, sub_apply, one_apply_eq_self,
    sum_apply, map_sub, map_sum, angularProj_angularProj,
    Finset.sum_ite_eq (Finset.range k) d, Finset.mem_range]
  split_ifs <;> simp

/-! ## Commutation with pointwise operators and radial multipliers -/

/-- `P_d` commutes with a bounded operator `L` of `H` applied pointwise. -/
theorem angularProj_compLp (d : ℕ) (L : H →L[ℂ] H) (u : Lp H 2 (volume : Measure Phys)) :
    angularProj d (L.compLp u) = L.compLp (angularProj d u) := by
  refine Lp.ext ?_
  have hslice := ae_memLp_sphereSlice (Lp.stronglyMeasurable u)
    ((memLp_two_iff_lintegral (Lp.stronglyMeasurable u).aestronglyMeasurable).1 (Lp.memLp u))
  have hr : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), ∀ i : Fin (2 * d + 1),
      angCoeff ⟨d, i⟩ (fun x => L (u x)) r = L (angCoeff ⟨d, i⟩ u r) := by
    filter_upwards [hslice] with r hr i
    unfold angCoeff
    rw [← L.integral_comp_comm (integrable_Yk_smul _ (integrable_of_memLp_sphere hr))]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    exact (L.map_smul_of_tower _ _).symm
  have h1 : (angularProj d (L.compLp u) : Phys → H) =ᵐ[volume] partialWave d (fun x => L (u x)) :=
    (coeFn_angularProj d _).trans (partialWave_congr_ae d (L.coeFn_compLp u))
  filter_upwards [h1, L.coeFn_compLp (angularProj d u), coeFn_angularProj d u,
    ae_of_ae_radius hr] with x hx hy hz hw
  rw [hx, hy, hz]
  simp only [partialWave, hw, map_sum, ContinuousLinearMap.map_smul_of_tower]

omit [CompleteSpace H] in
/-- `P_d` commutes with multiplication by a radial scalar function (pointwise form). -/
theorem partialWave_radial_smul (d : ℕ) (φ : ℝ → ℂ) (u : Phys → H) {x : Phys} (hx : x ≠ 0) :
    partialWave d (fun y => φ ‖y‖ • u y) x = φ ‖x‖ • partialWave d u x := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hc (i : Fin (2 * d + 1)) :
      angCoeff ⟨d, i⟩ (fun y => φ ‖y‖ • u y) ‖x‖ = φ ‖x‖ • angCoeff ⟨d, i⟩ u ‖x‖ := by
    unfold angCoeff
    rw [← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    have hn : ‖‖x‖ • (ω : Phys)‖ = ‖x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_eq_of_mem_sphere ω, mul_one]
    simp only [hn]
    rw [smul_comm]
  simp only [partialWave, hc, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_comm]

/-- `P_d` commutes with multiplication by a radial scalar function: whenever both
`φ(|x|) u(x)` and `φ(|x|) (P_d u)(x)` are square integrable, `P_d (φ u) = φ P_d u`. -/
theorem angularProj_radial_smul (d : ℕ) (φ : ℝ → ℂ) (u : Lp H 2 (volume : Measure Phys))
    (hm : MemLp (fun x => φ ‖x‖ • u x) 2 volume)
    (hm' : MemLp (fun x => φ ‖x‖ • angularProj d u x) 2 volume) :
    angularProj d (hm.toLp _) = hm'.toLp _ := by
  refine Lp.ext ?_
  have h1 := (coeFn_angularProj d (hm.toLp _)).trans (partialWave_congr_ae d hm.coeFn_toLp)
  filter_upwards [h1, hm'.coeFn_toLp, coeFn_angularProj d u, ae_phys_ne_zero] with x hx hy hz hw
  rw [hx, hy, hz, partialWave_radial_smul d φ _ hw]

/-! ## Self-adjointness -/

/-- An idempotent contraction of a complex inner product space is symmetric. -/
theorem inner_map_eq_of_idem_of_norm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (P : E →L[ℂ] E) (hidem : ∀ x, P (P x) = P x) (hnorm : ∀ x, ‖P x‖ ≤ ‖x‖) (x y : E) :
    ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ := by
  -- range ⟂ kernel
  have horth (a w : E) (hw : P w = 0) : ⟪P a, w⟫_ℂ = 0 := by
    set v := P a
    set c := ⟪v, w⟫_ℂ
    set s : ℝ := 1 / (‖w‖ ^ 2 + 1)
    have hs : 0 < s := by positivity
    have hsw : s * ‖w‖ ^ 2 < 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
      linarith
    set t : ℂ := -((s : ℂ) * (starRingEnd ℂ) c)
    have hPv : P (v + t • w) = v := by
      rw [map_add, map_smul, hw, smul_zero, add_zero]
      exact hidem a
    have h1 := hnorm (v + t • w)
    rw [hPv] at h1
    have h2 : ‖v‖ ^ 2 ≤ ‖v + t • w‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [@norm_add_sq ℂ, inner_smul_right, norm_smul] at h2
    have htc : t * c = -((s * ‖c‖ ^ 2 : ℝ) : ℂ) := by
      simp only [t, neg_mul, mul_assoc, Complex.conj_mul']
      push_cast
      ring
    have hnt : ‖t‖ = s * ‖c‖ := by
      simp only [t, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs,
        RCLike.norm_conj]
    rw [htc, hnt] at h2
    have hre : RCLike.re (-(((s * ‖c‖ ^ 2 : ℝ)) : ℂ)) = -(s * ‖c‖ ^ 2) := by
      rw [map_neg, neg_inj]
      exact Complex.ofReal_re _
    rw [hre] at h2
    have hc0 : ‖c‖ ^ 2 ≤ 0 := by
      have : s * ‖c‖ ^ 2 * (2 - s * ‖w‖ ^ 2) ≤ 0 := by nlinarith
      have h3 : 0 < 2 - s * ‖w‖ ^ 2 := by linarith
      have h4 : s * ‖c‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_left this h3
      exact nonpos_of_mul_nonpos_right (by linarith) hs
    have : ‖c‖ = 0 := by nlinarith [norm_nonneg c]
    exact norm_eq_zero.1 this
  have hk (z : E) : P (z - P z) = 0 := by rw [map_sub, hidem, sub_self]
  have e1 : ⟪P x, y⟫_ℂ = ⟪P x, P y⟫_ℂ := by
    have := horth x (y - P y) (hk y)
    rw [inner_sub_right, sub_eq_zero] at this
    exact this
  have e2 : ⟪x, P y⟫_ℂ = ⟪P x, P y⟫_ℂ := by
    have := horth y (x - P x) (hk x)
    rw [inner_sub_right, sub_eq_zero] at this
    rw [← inner_conj_symm, this, inner_conj_symm]
  rw [e1, e2]

/-- `⟪P_d u, v⟫ = ⟪u, P_d v⟫`. -/
theorem inner_angularProj_left (d : ℕ) (u v : Lp H 2 (volume : Measure Phys)) :
    ⟪angularProj d u, v⟫_ℂ = ⟪u, angularProj d v⟫_ℂ :=
  inner_map_eq_of_idem_of_norm_le (E := Lp H 2 (volume : Measure Phys)) (angularProj d)
    (angularProj_idem d) (norm_angularProj_le d) u v

/-! ## Parseval on the sphere -/

/-- **Parseval on `S²`, real scalars**: `∑ₖ (∫ Yₖ h dσ)² = ∫ h² dσ`. -/
theorem parseval_sphere_real {h : sphere (0 : Phys) 1 → ℝ} (hh : MemLp h 2 sphMeasure) :
    ∑' k, ENNReal.ofReal ((∫ ω, Yk k ω * h ω ∂sphMeasure) ^ 2) =
      ∫⁻ ω, ENNReal.ofReal (h ω ^ 2) ∂sphMeasure := by
  have hs := sphHarmBasis.hasSum_inner_mul_inner (hh.toLp h) (hh.toLp h)
  have hk (k : SphIdx) : ⟪hh.toLp h, sphHarmBasis k⟫_ℝ * ⟪sphHarmBasis k, hh.toLp h⟫_ℝ =
      (∫ ω, Yk k ω * h ω ∂sphMeasure) ^ 2 := by
    rw [real_inner_comm (sphHarmBasis k), ← sq, L2.inner_def]
    congr 1
    refine integral_congr_ae ?_
    rw [coe_sphHarmBasis]
    filter_upwards [sphHarmLp_ae k.1 k.2, hh.coeFn_toLp] with ω h1 h2
    simp only [sphHarmFamily, h1, h2, Yk]
    simp [mul_comm]
  have hhh : ⟪hh.toLp h, hh.toLp h⟫_ℝ = ∫ ω, h ω ^ 2 ∂sphMeasure := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hh.coeFn_toLp] with ω h2
    simp [h2, sq]
  simp only [hk, hhh] at hs
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs.summable, hs.tsum_eq,
    ofReal_integral_eq_lintegral_ofReal hh.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)]

omit [CompleteSpace H] in
private theorem enorm_sq_eq_tsum {w : Type*} (b : HilbertBasis w ℂ H) (y : H) :
    ‖y‖ₑ ^ 2 = ∑' j, (ENNReal.ofReal ((Complex.reCLM.comp ((innerSL ℂ (b j)).restrictScalars ℝ)) y
      ^ 2) + ENNReal.ofReal ((Complex.imCLM.comp ((innerSL ℂ (b j)).restrictScalars ℝ)) y ^ 2)) := by
  have hs := hasSum_norm_inner_sq b y
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← hs.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs.summable]
  refine tsum_congr fun j => ?_
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), Complex.sq_norm, Complex.normSq_apply]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply, Complex.reCLM_apply,
    Complex.imCLM_apply]
  ring_nf

/-- **Parseval on `S²` for `H`-valued functions** (`H` separable):
`∑ₖ ‖∫ Yₖ f dσ‖² = ∫ ‖f‖² dσ`. -/
theorem parseval_sphere [TopologicalSpace.SeparableSpace H] {f : sphere (0 : Phys) 1 → H}
    (hf : MemLp f 2 sphMeasure) :
    ∑' k, ‖∫ ω, Yk k ω • f ω ∂sphMeasure‖ₑ ^ 2 = ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂sphMeasure := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  have : Countable w := hilbertBasis_countable b
  set Re : w → H →L[ℝ] ℝ := fun j => Complex.reCLM.comp ((innerSL ℂ (b j)).restrictScalars ℝ)
  set Im : w → H →L[ℝ] ℝ := fun j => Complex.imCLM.comp ((innerSL ℂ (b j)).restrictScalars ℝ)
  have hfi := integrable_of_memLp_sphere hf
  set c : SphIdx → H := fun k => ∫ ω, Yk k ω • f ω ∂sphMeasure
  have hL (L : H →L[ℝ] ℝ) (k : SphIdx) : L (c k) = ∫ ω, Yk k ω * L (f ω) ∂sphMeasure := by
    simp only [c]
    rw [← L.integral_comp_comm (integrable_Yk_smul k hfi)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [map_smul, smul_eq_mul]
  have hParL (L : H →L[ℝ] ℝ) : ∑' k, ENNReal.ofReal (L (c k) ^ 2) =
      ∫⁻ ω, ENNReal.ofReal (L (f ω) ^ 2) ∂sphMeasure := by
    simp_rw [hL]
    exact parseval_sphere_real (h := fun ω => L (f ω)) (L.comp_memLp' hf)
  have hmeas (L : H →L[ℝ] ℝ) : AEMeasurable (fun ω => ENNReal.ofReal (L (f ω) ^ 2)) sphMeasure :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((L.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable).aemeasurable.pow_const 2)
  calc ∑' k, ‖c k‖ₑ ^ 2
      = ∑' k, ∑' j, (ENNReal.ofReal (Re j (c k) ^ 2) + ENNReal.ofReal (Im j (c k) ^ 2)) :=
        tsum_congr fun k => enorm_sq_eq_tsum b (c k)
    _ = ∑' j, (∑' k, ENNReal.ofReal (Re j (c k) ^ 2) + ∑' k, ENNReal.ofReal (Im j (c k) ^ 2)) := by
        rw [tsum_comm]
        exact tsum_congr fun j => tsum_add
    _ = ∑' j, (∫⁻ ω, ENNReal.ofReal (Re j (f ω) ^ 2) ∂sphMeasure +
          ∫⁻ ω, ENNReal.ofReal (Im j (f ω) ^ 2) ∂sphMeasure) := by
        simp_rw [hParL]
    _ = ∫⁻ ω, ∑' j, (ENNReal.ofReal (Re j (f ω) ^ 2) + ENNReal.ofReal (Im j (f ω) ^ 2))
          ∂sphMeasure := by
        have hm2 (j : w) : AEMeasurable (fun ω => ENNReal.ofReal (Re j (f ω) ^ 2) +
            ENNReal.ofReal (Im j (f ω) ^ 2)) sphMeasure := (hmeas _).add (hmeas _)
        rw [lintegral_tsum hm2]
        exact tsum_congr fun j => (lintegral_add_left' (hmeas _) _).symm
    _ = ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂sphMeasure :=
        lintegral_congr fun ω => (enorm_sq_eq_tsum b (f ω)).symm

/-! ## Completeness: `∑_d P_d = 1` strongly -/

omit [CompleteSpace H] in
/-- The energy of the degree-`d` partial wave in polar form. -/
theorem lintegral_partialWave_eq (d : ℕ) {u : Phys → H} (hu : StronglyMeasurable u) :
    ∫⁻ x, ‖partialWave d u x‖ₑ ^ 2 = ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ 2) * ∑ i : Fin (2 * d + 1), ‖angCoeff ⟨d, i⟩ u r‖ₑ ^ 2 := by
  have hP : Measurable fun x => ‖partialWave d u x‖ₑ ^ 2 :=
    (stronglyMeasurable_partialWave d hu).eNorm.pow_const 2
  rw [lintegral_polar_radial hP]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr0 => ?_
  simp_rw [partialWave_smul_sphere d u hr0]
  rw [lintegral_enorm_sq_sum_Yk, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- **Plancherel for the partial-wave decomposition** (`H` separable):
`∫ ‖u‖² = ∑_d ∫ ‖P_d u‖²`. -/
theorem lintegral_eq_tsum_partialWave [TopologicalSpace.SeparableSpace H] {u : Phys → H}
    (hu : StronglyMeasurable u) (hfin : ∫⁻ x, ‖u x‖ₑ ^ 2 < ∞) :
    ∫⁻ x, ‖u x‖ₑ ^ 2 = ∑' d, ∫⁻ x, ‖partialWave d u x‖ₑ ^ 2 := by
  have hG : Measurable fun x => ‖u x‖ₑ ^ 2 := hu.eNorm.pow_const 2
  have hm (d : ℕ) : AEMeasurable (fun r : ℝ => ENNReal.ofReal (r ^ 2) *
      ∑ i : Fin (2 * d + 1), ‖angCoeff ⟨d, i⟩ u r‖ₑ ^ 2) (volume.restrict (Ioi (0 : ℝ))) :=
    ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)).mul
      (Finset.measurable_fun_sum _ fun i _ =>
        (stronglyMeasurable_angCoeff _ hu).eNorm.pow_const 2)).aemeasurable
  simp_rw [lintegral_partialWave_eq _ hu]
  rw [lintegral_polar_radial hG, ← lintegral_tsum hm]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_memLp_sphereSlice hu hfin] with r hr
  rw [ENNReal.tsum_mul_left, ← parseval_sphere hr, tsum_sigma']
  simp only [tsum_fintype]
  rfl

/-- **Parseval for the degree projections** (`H` separable): `∑_d ‖P_d u‖² = ‖u‖²`. -/
theorem hasSum_norm_angularProj_sq [TopologicalSpace.SeparableSpace H]
    (u : Lp H 2 (volume : Measure Phys)) :
    HasSum (fun d => ‖angularProj d u‖ ^ 2) (‖u‖ ^ 2) := by
  have hu := Lp.stronglyMeasurable u
  have hfin : ∫⁻ x, ‖u x‖ₑ ^ 2 < ∞ :=
    (memLp_two_iff_lintegral hu.aestronglyMeasurable).1 (Lp.memLp u)
  have hnorm (v : Lp H 2 (volume : Measure Phys)) :
      ENNReal.ofReal (‖v‖ ^ 2) = ∫⁻ x, ‖v x‖ₑ ^ 2 := by
    rw [lintegral_enorm_sq_eq (Lp.memLp v), Lp.toLp_coeFn]
  have hd (d : ℕ) : ENNReal.ofReal (‖angularProj d u‖ ^ 2) = ∫⁻ x, ‖partialWave d u x‖ₑ ^ 2 := by
    rw [hnorm]
    exact lintegral_congr_ae ((coeFn_angularProj d u).mono fun x hx => by simp only [hx])
  have htot : ∑' d, ENNReal.ofReal (‖angularProj d u‖ ^ 2) = ENNReal.ofReal (‖u‖ ^ 2) := by
    simp_rw [hd]
    rw [hnorm, lintegral_eq_tsum_partialWave hu hfin]
  have hne : ∑' d, ENNReal.ofReal (‖angularProj d u‖ ^ 2) ≠ ∞ := by
    rw [htot]
    exact ENNReal.ofReal_ne_top
  have hsum := ENNReal.summable_toReal hne
  simp only [ENNReal.toReal_ofReal (sq_nonneg _)] at hsum
  convert hsum.hasSum using 1
  rw [← ENNReal.toReal_ofReal (sq_nonneg ‖u‖), ← htot,
    ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _)]

theorem inner_angularProj_self (d : ℕ) (u : Lp H 2 (volume : Measure Phys)) :
    ⟪u, angularProj d u⟫_ℂ = (‖angularProj d u‖ : ℂ) ^ 2 := by
  calc ⟪u, angularProj d u⟫_ℂ = ⟪u, angularProj d (angularProj d u)⟫_ℂ := by
        rw [angularProj_idem]
    _ = ⟪angularProj d u, angularProj d u⟫_ℂ := (inner_angularProj_left d u _).symm
    _ = (‖angularProj d u‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K _

theorem inner_angularProj_angularProj (d e : ℕ) (u : Lp H 2 (volume : Measure Phys)) :
    ⟪angularProj d u, angularProj e u⟫_ℂ =
      if d = e then (‖angularProj d u‖ : ℂ) ^ 2 else 0 := by
  rw [inner_angularProj_left, angularProj_angularProj]
  by_cases h : d = e
  · subst h
    simp only [↓reduceIte]
    exact inner_angularProj_self d u
  · simp only [h, ↓reduceIte, inner_zero_right]

/-- `‖u - ∑_{d<N} P_d u‖² = ‖u‖² - ∑_{d<N} ‖P_d u‖²`. -/
theorem norm_sub_sum_angularProj_sq (N : ℕ) (u : Lp H 2 (volume : Measure Phys)) :
    ‖u - ∑ d ∈ Finset.range N, angularProj d u‖ ^ 2 =
      ‖u‖ ^ 2 - ∑ d ∈ Finset.range N, ‖angularProj d u‖ ^ 2 := by
  set A : ℝ := ∑ d ∈ Finset.range N, ‖angularProj d u‖ ^ 2
  have h1 : ⟪u, ∑ d ∈ Finset.range N, angularProj d u⟫_ℂ = (A : ℂ) := by
    rw [inner_sum]
    push_cast [A]
    exact Finset.sum_congr rfl fun d _ => inner_angularProj_self d u
  have hre : RCLike.re ⟪u, ∑ d ∈ Finset.range N, angularProj d u⟫_ℂ = A := by
    rw [h1]
    simp
  have h2 : ‖∑ d ∈ Finset.range N, angularProj d u‖ ^ 2 = A := by
    have : ⟪∑ d ∈ Finset.range N, angularProj d u, ∑ d ∈ Finset.range N, angularProj d u⟫_ℂ =
        (A : ℂ) := by
      rw [sum_inner]
      push_cast [A]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [inner_sum, Finset.sum_eq_single d]
      · rw [inner_angularProj_angularProj]
        simp only [↓reduceIte]
      · intro e _ he
        rw [inner_angularProj_angularProj]
        simp [Ne.symm he]
      · intro h
        exact absurd hd h
    have := congrArg Complex.re this
    rw [inner_self_eq_norm_sq_to_K] at this
    exact_mod_cast this
  rw [@norm_sub_sq ℂ, hre, h2]
  ring

/-- **Completeness: `∑_d P_d = 1` strongly** (`H` separable). -/
theorem tendsto_sum_angularProj [TopologicalSpace.SeparableSpace H]
    (u : Lp H 2 (volume : Measure Phys)) :
    Tendsto (fun N => ∑ d ∈ Finset.range N, angularProj d u) atTop (𝓝 u) := by
  have hs := (hasSum_norm_angularProj_sq u).tendsto_sum_nat
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun N => ‖u‖ ^ 2 - ∑ d ∈ Finset.range N, ‖angularProj d u‖ ^ 2) atTop
      (𝓝 0) := by
    have := (tendsto_const_nhds (x := ‖u‖ ^ 2)).sub hs
    rwa [sub_self] at this
  have h1 : Tendsto (fun N => ‖∑ d ∈ Finset.range N, angularProj d u - u‖ ^ 2) atTop (𝓝 0) := by
    refine h0.congr fun N => ?_
    rw [← norm_sub_sum_angularProj_sq, norm_sub_rev]
  have h2 := h1.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using h2

end ThermalCrystals.Ground
