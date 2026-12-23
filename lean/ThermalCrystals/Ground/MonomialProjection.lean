module

public import ThermalCrystals.Ground.HarmonicMonomialCoupling
public import ThermalCrystals.Ground.AngularTaylorSelection

/-!
# Projection of a monomial times a function of small high degrees

On the sphere of radius `r` the part of degree `d` of `x ^ ι G(x)` is a combination of the angular
coefficients of `G` of the degrees `e ≤ d + |ι|`. If the part of `G` of degree at least `m` is
`O(r ^ m)`, the degrees `e ≥ m` contribute `O(r ^ (2 (m - d)))` after division by `r ^ d`.
-/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
namespace ThermalCrystals.Ground

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The norm of the spherical harmonic `Y_{e,i}` in `L¹` of the sphere. -/
def harmonicMass (e : ℕ) (i : Fin (2 * e + 1)) : ℝ :=
  ∫ ω : sphere (0 : Phys) 1, |Yk ⟨e, i⟩ ω| ∂sphMeasure

theorem harmonicMass_nonneg (e : ℕ) (i : Fin (2 * e + 1)) : 0 ≤ harmonicMass e i :=
  integral_nonneg fun _ => abs_nonneg _

private theorem harmonic_integrable (k : SphIdx) :
    Integrable (fun ω : sphere (0 : Phys) 1 => |Yk k ω|) sphMeasure :=
  (((continuous_Yk k).comp continuous_subtype_val).abs).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

omit [CompleteSpace K] in
/-- An angular coefficient is bounded by the supremum on the sphere. -/
theorem norm_angCoeff_le {G : Phys → K} {r B : ℝ} (e : ℕ) (i : Fin (2 * e + 1))
    (h : ∀ᵐ ω : sphere (0 : Phys) 1 ∂sphMeasure, ‖G (r • (ω : Phys))‖ ≤ B) :
    ‖angCoeff ⟨e, i⟩ G r‖ ≤ harmonicMass e i * B := by
  rw [harmonicMass, ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((harmonic_integrable ⟨e, i⟩).mul_const B) ?_
  filter_upwards [h] with ω hω
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hω (abs_nonneg _)

/-- The angular coefficients of degree at least `m` depend only on the part of degree at least
`m`. -/
theorem angCoeff_tail {G : Phys → K} {r : ℝ} (hr : 0 < r)
    (hG : Integrable (fun ω : sphere (0 : Phys) 1 => G (r • (ω : Phys))) sphMeasure)
    {m e : ℕ} (he : m ≤ e) (i : Fin (2 * e + 1)) :
    angCoeff ⟨e, i⟩ G r =
      angCoeff ⟨e, i⟩ (fun x => G x - ∑ d ∈ Finset.range m, partialWave d G x) r := by
  have wave (d : ℕ) : Integrable (fun ω : sphere (0 : Phys) 1 =>
      Yk ⟨e, i⟩ ω • partialWave d G (r • (ω : Phys))) sphMeasure := by
    simp_rw [partialWave_smul_sphere d G hr, Finset.smul_sum]
    exact integrable_finsetSum _ fun j _ => integrable_Yk_mul_Yk_smul _ _ _
  have zero (d : ℕ) (hd : d ∈ Finset.range m) : angCoeff ⟨e, i⟩ (partialWave d G) r = 0 := by
    rw [angCoeff_partialWave _ d G hr, ite_eq_right]
    have := Finset.mem_range.mp hd
    exact (show e ≠ d by omega)
  unfold angCoeff
  simp_rw [smul_sub, Finset.smul_sum]
  rw [integral_sub (integrable_Yk_smul _ hG) (integrable_finsetSum _ fun d _ => wave d),
    integral_finsetSum _ fun d _ => wave d, Finset.sum_eq_zero, sub_zero]
  exact fun d hd => zero d hd

/-- The constant in the bound of the contribution of the high degrees. -/
def monomialMass (d : ℕ) (a : Fin (2 * d + 1)) {j : ℕ} (ι : Fin j → Fin 3) (m : ℕ) : ℝ :=
  ∑ l ∈ Finset.range (j + d + 1), ∑ i : Fin (2 * (m + l) + 1),
    |harmonicMonomialCoupling d a ι (m + l) i| * harmonicMass (m + l) i

theorem monomialMass_nonneg (d : ℕ) (a : Fin (2 * d + 1)) {j : ℕ} (ι : Fin j → Fin 3) (m : ℕ) :
    0 ≤ monomialMass d a ι m :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (abs_nonneg _) (harmonicMass_nonneg _ _)

/-- **A monomial times a function of small high degrees**: up to `O(r ^ p)` the part of degree
`d`, divided by `r ^ d`, is a combination of the angular coefficients of degree less than `m`. -/
theorem projected_monomial {G : Phys → K} {r B : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hB : 0 ≤ B)
    (hG : Integrable (fun ω : sphere (0 : Phys) 1 => G (r • (ω : Phys))) sphMeasure)
    {m d p : ℕ} (hd : p + 2 * d ≤ 2 * m)
    (tail : ∀ᵐ ω : sphere (0 : Phys) 1 ∂sphMeasure,
      ‖G (r • (ω : Phys)) - ∑ e ∈ Finset.range m, partialWave e G (r • (ω : Phys))‖ ≤ B * r ^ m)
    (a : Fin (2 * d + 1)) {j : ℕ} (ι : Fin j → Fin 3) (θ : K) :
    ‖((r⁻¹ ^ d : ℝ) : ℂ) * (∫ ω : sphere (0 : Phys) 1, (Yk ⟨d, a⟩ ω : ℂ) *
        (((∏ t, (r • (ω : Phys)) (ι t) : ℝ) : ℂ) * inner ℂ θ (G (r • (ω : Phys)))) ∂sphMeasure) -
      ∑ e ∈ Finset.range m, ∑ i : Fin (2 * e + 1),
        ((harmonicMonomialCoupling d a ι e i * r ^ (j + e - d) : ℝ) : ℂ) *
          inner ℂ θ ((r⁻¹ ^ e : ℝ) • angCoeff ⟨e, i⟩ G r)‖ ≤
      monomialMass d a ι m * B * ‖θ‖ * r ^ p := by
  let X (e : ℕ) : ℂ := ∑ i : Fin (2 * e + 1),
    ((harmonicMonomialCoupling d a ι e i * r ^ (j + e - d) : ℝ) : ℂ) *
      inner ℂ θ ((r⁻¹ ^ e : ℝ) • angCoeff ⟨e, i⟩ G r)
  have real (t : ℝ) (v : K) : inner ℂ θ (t • v) = (t : ℂ) * inner ℂ θ v :=
    inner_ofReal_smul_right θ v t
  have mono : Continuous fun ω : sphere (0 : Phys) 1 =>
      Yk ⟨d, a⟩ ω * peval (ColumnRegularity.angularJetMonomial ι) (r • (ω : Phys)) :=
    ((continuous_Yk ⟨d, a⟩).comp continuous_subtype_val).mul
      ((continuous_peval _).comp (continuous_subtype_val.const_smul r))
  have whole : ((r⁻¹ ^ d : ℝ) : ℂ) * (∫ ω : sphere (0 : Phys) 1, (Yk ⟨d, a⟩ ω : ℂ) *
        (((∏ t, (r • (ω : Phys)) (ι t) : ℝ) : ℂ) * inner ℂ θ (G (r • (ω : Phys)))) ∂sphMeasure) =
      ∑ e ∈ Finset.range (j + d + 1), X e := by
    have proj := taylorProjection_product K j (ColumnRegularity.angularJetMonomial ι) (ColumnRegularity.angularJetMonomial_homogeneous ι) G ⟨d, a⟩ r hr hG
    have pull : (∫ ω : sphere (0 : Phys) 1, (Yk ⟨d, a⟩ ω : ℂ) *
        (((∏ t, (r • (ω : Phys)) (ι t) : ℝ) : ℂ) * inner ℂ θ (G (r • (ω : Phys)))) ∂sphMeasure) =
        inner ℂ θ (angCoeff ⟨d, a⟩ (fun x => peval (ColumnRegularity.angularJetMonomial ι) x • G x) r) := by
      unfold angCoeff
      simp_rw [smul_smul]
      rw [← integral_inner (integrable_sphere_smul mono hG)]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      dsimp only
      rw [real, ColumnRegularity.peval_angularJetMonomial, Complex.ofReal_mul, mul_assoc]
    rw [pull, proj]
    change _ * inner ℂ θ (r ^ j • ∑ e ∈ Finset.range (j + d + 1), ∑ i : Fin (2 * e + 1),
      harmonicMonomialCoupling d a ι e i • angCoeff ⟨e, i⟩ G r) = _
    rw [real, inner_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [inner_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real, real]
    by_cases h : harmonicMonomialCoupling d a ι e i = 0
    · simp only [h, zero_mul, mul_zero, Complex.ofReal_zero]
    have de : d ≤ j + e := le_of_not_gt fun lt => h (harmonicMonomialCoupling_eq_zero a ι i (.inl lt))
    have hp : ((r⁻¹ ^ d : ℝ) : ℂ) * ((r ^ j : ℝ) : ℂ) =
        ((r ^ (j + e - d) : ℝ) : ℂ) * ((r⁻¹ ^ e : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, harmonicMonomial_power_eq hr de]
    rw [Complex.ofReal_mul]
    linear_combination ((harmonicMonomialCoupling d a ι e i : ℂ) * inner ℂ θ (angCoeff ⟨e, i⟩ G r)) * hp
  have vanish (e : ℕ) (he : j + d + 1 ≤ e) : X e = 0 :=
    Finset.sum_eq_zero fun i _ => by
      rw [harmonicMonomialCoupling_eq_zero a ι i (.inr (.inl (by omega))), zero_mul, Complex.ofReal_zero,
        zero_mul]
  have split : ∑ e ∈ Finset.range (j + d + 1), X e =
      ∑ e ∈ Finset.range m, X e + ∑ l ∈ Finset.range (j + d + 1), X (m + l) := by
    rw [← Finset.sum_range_add]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun e _ he => vanish e ?_
    exact not_lt.mp fun h => he (Finset.mem_range.mpr h)
  have high (l : ℕ) : ‖X (m + l)‖ ≤ (∑ i : Fin (2 * (m + l) + 1),
      |harmonicMonomialCoupling d a ι (m + l) i| * harmonicMass (m + l) i) * (B * ‖θ‖ * r ^ p) := by
    rw [Finset.sum_mul]
    refine norm_sum_le_of_le _ fun i _ => ?_
    by_cases h : harmonicMonomialCoupling d a ι (m + l) i = 0
    · simp only [h, zero_mul, Complex.ofReal_zero, norm_zero, abs_zero, le_refl]
    have order : m + l ≤ j + d := by
      by_contra lt
      exact h (harmonicMonomialCoupling_eq_zero a ι i (.inr (.inl (by omega))))
    have small : ‖angCoeff ⟨m + l, i⟩ G r‖ ≤ harmonicMass (m + l) i * (B * r ^ m) := by
      rw [angCoeff_tail hr hG (Nat.le_add_right m l) i]
      exact norm_angCoeff_le _ i tail
    have hinner : ‖inner ℂ θ ((r⁻¹ ^ (m + l) : ℝ) • angCoeff ⟨m + l, i⟩ G r)‖ ≤
        ‖θ‖ * (r⁻¹ ^ (m + l) * (harmonicMass (m + l) i * (B * r ^ m))) := by
      refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left small (by positivity)
    have power : r ^ (j + (m + l) - d) * r⁻¹ ^ (m + l) * r ^ m ≤ r ^ p := by
      have e1 : r ^ (j + (m + l) - d) * r⁻¹ ^ (m + l) * r ^ m = r ^ (j + m - d) := by
        have : j + (m + l) - d + m = (j + m - d) + (m + l) := by omega
        rw [mul_right_comm, ← pow_add, this, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hr.ne',
          one_pow, mul_one]
      rw [e1]
      exact pow_le_pow_of_le_one hr.le hr1 (by omega)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤
      r ^ (j + (m + l) - d))]
    have mass := harmonicMass_nonneg (m + l) i
    calc _ ≤ |harmonicMonomialCoupling d a ι (m + l) i| * r ^ (j + (m + l) - d) *
          (‖θ‖ * (r⁻¹ ^ (m + l) * (harmonicMass (m + l) i * (B * r ^ m)))) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = |harmonicMonomialCoupling d a ι (m + l) i| * harmonicMass (m + l) i * (B * ‖θ‖) *
          (r ^ (j + (m + l) - d) * r⁻¹ ^ (m + l) * r ^ m) := by ring
      _ ≤ |harmonicMonomialCoupling d a ι (m + l) i| * harmonicMass (m + l) i * (B * ‖θ‖) * r ^ p :=
          mul_le_mul_of_nonneg_left power (by positivity)
      _ = _ := by ring
  rw [whole, split, add_sub_cancel_left]
  refine (norm_sum_le_of_le _ fun l _ => high l).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, monomialMass]
  ring

/-- A family of operators on the sphere whose pairings with `θ` are polynomials in `x`, up to the
error `E`: the part of degree `d` of its values on `G` is a combination of the angular coefficients
of `G` of degree less than `m`. -/
theorem projected_multiplier {W : Type} [Fintype W] {G : Phys → K} {r B A E : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hG : Integrable (fun ω : sphere (0 : Phys) 1 => G (r • (ω : Phys))) sphMeasure)
    {m d p : ℕ} (hd : p + 2 * d ≤ 2 * m)
    (tail : ∀ᵐ ω : sphere (0 : Phys) 1 ∂sphMeasure,
      ‖G (r • (ω : Phys)) - ∑ e ∈ Finset.range m, partialWave e G (r • (ω : Phys))‖ ≤ B * r ^ m)
    (bound : ∀ᵐ ω : sphere (0 : Phys) 1 ∂sphMeasure, ‖G (r • (ω : Phys))‖ ≤ A)
    (a : Fin (2 * d + 1)) (T : sphere (0 : Phys) 1 → K →L[ℂ] K) (hT : Continuous T) (θ : K)
    (j : W → ℕ) (ι : ∀ w, Fin (j w) → Fin 3) (s : W → ℝ) (φ : W → K)
    (expand : ∀ (ω : sphere (0 : Phys) 1) (v : K), ‖inner ℂ θ (T ω v) -
      ∑ w, ((s w * ∏ t, (r • (ω : Phys)) (ι w t) : ℝ) : ℂ) * inner ℂ (φ w) v‖ ≤ E * ‖v‖) :
    ‖((r⁻¹ ^ d : ℝ) : ℂ) * (∫ ω : sphere (0 : Phys) 1, (Yk ⟨d, a⟩ ω : ℂ) *
        inner ℂ θ (T ω (G (r • (ω : Phys)))) ∂sphMeasure) -
      ∑ w, ∑ e ∈ Finset.range m, ∑ i : Fin (2 * e + 1),
        ((s w * harmonicMonomialCoupling d a (ι w) e i * r ^ (j w + e - d) : ℝ) : ℂ) *
          inner ℂ (φ w) ((r⁻¹ ^ e : ℝ) • angCoeff ⟨e, i⟩ G r)‖ ≤
      r⁻¹ ^ d * (harmonicMass d a * (E * A)) +
        ∑ w, |s w| * (monomialMass d a (ι w) m * B * ‖φ w‖ * r ^ p) := by
  let σ : Measure (sphere (0 : Phys) 1) := sphMeasure
  let Y : sphere (0 : Phys) 1 → ℝ := fun ω => Yk ⟨d, a⟩ ω
  let q : W → sphere (0 : Phys) 1 → ℝ := fun w ω => ∏ t, (r • (ω : Phys)) (ι w t)
  let u : sphere (0 : Phys) 1 → K := fun ω => G (r • (ω : Phys))
  have cY : Continuous Y := (continuous_Yk ⟨d, a⟩).comp continuous_subtype_val
  have cq (w : W) : Continuous (q w) := continuous_finsetProd _ fun t _ =>
    ((continuous_apply (ι w t)).comp (PiLp.continuous_ofLp 2 _)).comp
      (continuous_subtype_val.const_smul r)
  have weight {f : sphere (0 : Phys) 1 → ℝ} (hf : Continuous f) {g : sphere (0 : Phys) 1 → ℂ}
      (hg : Integrable g σ) : Integrable (fun ω => (f ω : ℂ) * g ω) σ := by
    simpa only [Complex.real_smul] using integrable_sphere_smul hf hg
  obtain ⟨BT, hBT⟩ := isCompact_univ.exists_bound_of_continuousOn hT.continuousOn
  have iT : Integrable (fun ω => T ω (u ω)) σ := by
    refine Integrable.mono' (hG.norm.const_mul BT)
      (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        (hT.aestronglyMeasurable.prodMk hG.1)) (ae_of_all _ fun ω => ?_)
    exact ((T ω).le_opNorm (u ω)).trans
      (mul_le_mul_of_nonneg_right (hBT ω (mem_univ _)) (norm_nonneg _))
  have i0 : Integrable (fun ω => (Y ω : ℂ) * inner ℂ θ (T ω (u ω))) σ :=
    weight cY (iT.const_inner (𝕜 := ℂ) θ)
  have i1 (w : W) : Integrable (fun ω => (Y ω : ℂ) * ((q w ω : ℂ) * inner ℂ (φ w) (u ω))) σ :=
    weight cY (weight (cq w) (hG.const_inner (𝕜 := ℂ) (φ w)))
  let D : ℂ := ∫ ω, (Y ω : ℂ) * (inner ℂ θ (T ω (u ω)) -
    ∑ w, ((s w * q w ω : ℝ) : ℂ) * inner ℂ (φ w) (u ω)) ∂σ
  have split : (∫ ω, (Y ω : ℂ) * inner ℂ θ (T ω (u ω)) ∂σ) =
      D + ∑ w, (s w : ℂ) * ∫ ω, (Y ω : ℂ) * ((q w ω : ℂ) * inner ℂ (φ w) (u ω)) ∂σ := by
    have i2 : Integrable (fun ω => ∑ w, (s w : ℂ) *
        ((Y ω : ℂ) * ((q w ω : ℂ) * inner ℂ (φ w) (u ω)))) σ :=
      integrable_finsetSum _ fun w _ => (i1 w).const_mul _
    have eq : D = (∫ ω, (Y ω : ℂ) * inner ℂ θ (T ω (u ω)) ∂σ) -
        ∫ ω, ∑ w, (s w : ℂ) * ((Y ω : ℂ) * ((q w ω : ℂ) * inner ℂ (φ w) (u ω))) ∂σ := by
      rw [← integral_sub i0 i2]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      dsimp only
      rw [mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Complex.ofReal_mul]
      ring
    rw [eq, integral_finsetSum _ fun w _ => (i1 w).const_mul _]
    simp_rw [integral_const_mul]
    ring
  have small : ‖D‖ ≤ harmonicMass d a * (E * A) := by
    rw [harmonicMass, ← integral_mul_const]
    refine norm_integral_le_of_norm_le ((harmonic_integrable ⟨d, a⟩).mul_const _) ?_
    filter_upwards [bound] with ω hω
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((expand ω (u ω)).trans (mul_le_mul_of_nonneg_left hω hE))
      (abs_nonneg _)
  have term (w : W) := projected_monomial hr hr1 hB hG hd tail a (ι w) (φ w)
  have total : ((r⁻¹ ^ d : ℝ) : ℂ) * (∫ ω, (Y ω : ℂ) * inner ℂ θ (T ω (u ω)) ∂σ) -
      ∑ w, ∑ e ∈ Finset.range m, ∑ i : Fin (2 * e + 1),
        ((s w * harmonicMonomialCoupling d a (ι w) e i * r ^ (j w + e - d) : ℝ) : ℂ) *
          inner ℂ (φ w) ((r⁻¹ ^ e : ℝ) • angCoeff ⟨e, i⟩ G r) =
      ((r⁻¹ ^ d : ℝ) : ℂ) * D + ∑ w, (s w : ℂ) *
        (((r⁻¹ ^ d : ℝ) : ℂ) * (∫ ω, (Y ω : ℂ) * ((q w ω : ℂ) * inner ℂ (φ w) (u ω)) ∂σ) -
          ∑ e ∈ Finset.range m, ∑ i : Fin (2 * e + 1),
            ((harmonicMonomialCoupling d a (ι w) e i * r ^ (j w + e - d) : ℝ) : ℂ) *
              inner ℂ (φ w) ((r⁻¹ ^ e : ℝ) • angCoeff ⟨e, i⟩ G r)) := by
    rw [split, mul_add, add_sub_assoc, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [mul_sub, Finset.mul_sum]
    congr 1
    · ring
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring
  refine (le_of_eq (congrArg norm total)).trans ((norm_add_le _ _).trans (add_le_add ?_ ?_))
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left small (by positivity)
  · refine norm_sum_le_of_le _ fun w _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (term w) (abs_nonneg _)

end ThermalCrystals.Ground
