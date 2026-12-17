import ThermalCrystals.Ground.TheoremJPi1Continuity

/-!
# Π₁ preserves local integrability on the chart ball

`theoremJ_pi1_locallyIntegrable : theoremJ_pi1_locallyIntegrable_statement`.

* `theoremJ_lintegral_sphereAverage`: polar coordinates in `y`, slice by slice in `X`:
  `∫⁻ z, ∫⁻ ω, F(X, ‖y‖ω) dσ = σ(S²) ∫⁻ z, F z`.
* `chartPi1_enorm_le`: `‖Π₁G z‖ₑ ≤ 3B² ∫⁻ ω, ‖G(X, ‖y‖ω)‖ₑ dσ`.
* `chartPi1_stronglyMeasurable`: Π₁ of a strongly measurable function is strongly measurable.
* `chartPi1_ae_congr`: Π₁ respects almost-everywhere equality (a null set meets almost every
  `y`-sphere in a null set).
* `chartPi1_integrable`: Π₁ maps `L¹(Chart d)` to itself.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology ENNReal
namespace ThermalCrystals.Ground
open AxisBootstrap

variable {d : ℕ}

/-! ## Polar coordinates in `y` -/

theorem theoremJ_measurable_sphere_point :
    Measurable fun p : Chart d × sphere (0 : Phys) 1 =>
      ((p.1.1, ‖p.1.2‖ • (p.2 : Phys)) : Chart d) :=
  (measurable_fst.fst).prodMk
    ((measurable_norm.comp measurable_fst.snd).smul (measurable_subtype_coe.comp measurable_snd))

/-- The sphere average of a measurable function, as a function on the chart, is measurable. -/
theorem theoremJ_measurable_sphereAverage {F : Chart d → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun z : Chart d => ∫⁻ ω, F (z.1, ‖z.2‖ • (ω : Phys)) ∂sphMeasure :=
  (hF.comp theoremJ_measurable_sphere_point).lintegral_prod_right'

/-- One `X`-slice of the sphere-average identity. -/
theorem theoremJ_lintegral_sphereAverage_slice {f : Phys → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y : Phys, (∫⁻ ω, f (‖y‖ • (ω : Phys)) ∂sphMeasure) =
      sphMeasure univ * ∫⁻ y : Phys, f y := by
  have hH : Measurable fun s : ℝ => ∫⁻ ω, f (s • (ω : Phys)) ∂sphMeasure :=
    (hf.comp measurable_smul_sphere).lintegral_prod_right'
  have hH' : Measurable fun y : Phys => ∫⁻ ω, f (‖y‖ • (ω : Phys)) ∂sphMeasure :=
    hH.comp measurable_norm
  rw [lintegral_polar_radial hH', lintegral_polar_radial hf,
    ← lintegral_const_mul' _ _ (measure_ne_top _ _)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr0 : 0 ≤ r := le_of_lt hr
  have e : ∀ ω : sphere (0 : Phys) 1, ‖r • (ω : Phys)‖ = r := fun ω => by
    rw [norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_of_nonneg hr0]
  simp only [e, lintegral_const]
  ring

/-- **Sphere-average identity**: `∫⁻ z, ∫⁻ ω, F(X, ‖y‖ω) dσ = σ(S²) ∫⁻ z, F z`. -/
theorem theoremJ_lintegral_sphereAverage {F : Chart d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z : Chart d, (∫⁻ ω, F (z.1, ‖z.2‖ • (ω : Phys)) ∂sphMeasure) =
      sphMeasure univ * ∫⁻ z : Chart d, F z := by
  rw [Measure.volume_eq_prod, lintegral_prod _ (theoremJ_measurable_sphereAverage hF).aemeasurable,
    lintegral_prod _ hF.aemeasurable, ← lintegral_const_mul' _ _ (measure_ne_top _ _)]
  refine lintegral_congr fun X => ?_
  exact theoremJ_lintegral_sphereAverage_slice (f := fun y => F (X, y))
    (hF.comp (measurable_const.prodMk measurable_id))

/-! ## The pointwise bound -/

theorem chartPi1_enorm_le (G : Chart d → ℂ) (z : Chart d) :
    ‖chartPi1 G z‖ₑ ≤ ENNReal.ofReal (3 * (Classical.choose exists_dipole_harmonic_bound) ^ 2) *
      ∫⁻ ω, ‖G (z.1, ‖z.2‖ • (ω : Phys))‖ₑ ∂sphMeasure := by
  obtain ⟨hB0, hB⟩ := Classical.choose_spec exists_dipole_harmonic_bound
  set B := Classical.choose exists_dipole_harmonic_bound
  have hunit : ‖‖z.2‖⁻¹ • z.2‖ ≤ 1 := by
    rw [norm_smul, norm_inv, norm_norm]
    by_cases hy : z.2 = 0
    · simp [hy]
    · rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  have hY : ∀ i : Fin 3, ∀ x : Phys, ‖x‖ ≤ 1 → ‖(Yk ⟨1, i⟩ x : ℝ)‖ₑ ≤ ENNReal.ofReal B :=
    fun i x hx => by
      rw [← ofReal_norm, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal (hB i x hx)
  have hcoef : ∀ i : Fin 3,
      ‖angCoeff ⟨1, i⟩ (fun y : Phys => G (z.1, y)) ‖z.2‖‖ₑ ≤
        ENNReal.ofReal B * ∫⁻ ω, ‖G (z.1, ‖z.2‖ • (ω : Phys))‖ₑ ∂sphMeasure := fun i => by
    unfold angCoeff
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ω => ?_
    rw [eNorm_smul]
    exact mul_le_mul' (hY i ω (by simp [norm_eq_of_mem_sphere ω])) le_rfl
  unfold chartPi1 partialWave
  refine (eNorm_sum_le _ _).trans ?_
  calc ∑ i : Fin (2*1+1), ‖Yk ⟨1, i⟩ (‖z.2‖⁻¹ • z.2) • angCoeff ⟨1, i⟩ (fun y => G (z.1, y)) ‖z.2‖‖ₑ
      ≤ ∑ _i : Fin (2*1+1), ENNReal.ofReal B *
          (ENNReal.ofReal B * ∫⁻ ω, ‖G (z.1, ‖z.2‖ • (ω : Phys))‖ₑ ∂sphMeasure) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [eNorm_smul]
        exact mul_le_mul' (hY i _ hunit) (hcoef i)
    _ = ENNReal.ofReal (3 * B ^ 2) * ∫⁻ ω, ‖G (z.1, ‖z.2‖ • (ω : Phys))‖ₑ ∂sphMeasure := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (by norm_num), sq, ENNReal.ofReal_mul hB0]
        have h3 : ENNReal.ofReal 3 = 3 := by norm_num
        rw [h3]
        push_cast
        ring

/-! ## Measurability -/

theorem chartPi1_stronglyMeasurable {G : Chart d → ℂ} (hG : StronglyMeasurable G) :
    StronglyMeasurable (chartPi1 G) := by
  have hA : ∀ i : Fin 3, StronglyMeasurable fun p : Dim (2*d+1) × ℝ =>
      ∫ ω, Yk ⟨1, i⟩ ω • G (p.1, p.2 • (ω : Phys)) ∂sphMeasure := fun i => by
    have hm : Measurable fun q : (Dim (2*d+1) × ℝ) × sphere (0 : Phys) 1 =>
        ((q.1.1, q.1.2 • (q.2 : Phys)) : Chart d) :=
      measurable_fst.fst.prodMk (measurable_fst.snd.smul (measurable_subtype_coe.comp measurable_snd))
    have hF : StronglyMeasurable fun q : (Dim (2*d+1) × ℝ) × sphere (0 : Phys) 1 =>
        Yk ⟨1, i⟩ q.2 • G (q.1.1, q.1.2 • (q.2 : Phys)) :=
      (((continuous_Yk _).comp (continuous_subtype_val.comp continuous_snd)).stronglyMeasurable).smul
        (hG.comp_measurable hm)
    exact hF.integral_prod_right'
  have e : chartPi1 G = fun z : Chart d => ∑ i : Fin (2*1+1),
      Yk ⟨1, i⟩ (‖z.2‖⁻¹ • z.2) •
        (fun p : Dim (2*d+1) × ℝ => ∫ ω, Yk ⟨1, i⟩ ω • G (p.1, p.2 • (ω : Phys)) ∂sphMeasure)
          (z.1, ‖z.2‖) := rfl
  rw [e]
  refine Finset.stronglyMeasurable_fun_sum _ fun i _ => ?_
  exact ((continuous_Yk _).measurable.comp (measurable_unitDir.comp measurable_snd)).stronglyMeasurable.smul
    ((hA i).comp_measurable (measurable_fst.prodMk (measurable_norm.comp measurable_snd)))

/-- Π₁ respects almost-everywhere equality. -/
theorem chartPi1_ae_congr {G G' : Chart d → ℂ} (h : G =ᵐ[volume] G') :
    chartPi1 G =ᵐ[volume] chartPi1 G' := by
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  set F : Chart d → ℝ≥0∞ := N.indicator 1
  have hF : Measurable F := measurable_one.indicator hNm
  have hzero : ∫⁻ z : Chart d, (∫⁻ ω, F (z.1, ‖z.2‖ • (ω : Phys)) ∂sphMeasure) = 0 := by
    rw [theoremJ_lintegral_sphereAverage hF, lintegral_indicator_one hNm, hN0, mul_zero]
  have hae := (lintegral_eq_zero_iff (theoremJ_measurable_sphereAverage hF)).mp hzero
  filter_upwards [hae] with z hz
  have hω : ∀ᵐ (ω : sphere (0 : Phys) 1) ∂sphMeasure,
      G (z.1, ‖z.2‖ • (ω : Phys)) = G' (z.1, ‖z.2‖ • (ω : Phys)) := by
    have h0 : ∫⁻ ω, F (z.1, ‖z.2‖ • (ω : Phys)) ∂sphMeasure = 0 := hz
    have hmω : Measurable fun ω : sphere (0 : Phys) 1 => F (z.1, ‖z.2‖ • (ω : Phys)) :=
      hF.comp (measurable_const.prodMk ((measurable_const (a := ‖z.2‖)).smul measurable_subtype_coe))
    rw [lintegral_eq_zero_iff hmω] at h0
    filter_upwards [h0] with ω hω
    by_contra hne
    have hmem : ((z.1, ‖z.2‖ • (ω : Phys)) : Chart d) ∈ N := hNsub hne
    simp [F, Set.indicator_of_mem hmem] at hω
  unfold chartPi1 partialWave
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  unfold angCoeff
  refine integral_congr_ae ?_
  filter_upwards [hω] with ω hω
  simp only [hω]

theorem chartPi1_aestronglyMeasurable {G : Chart d → ℂ} (hG : AEStronglyMeasurable G volume) :
    AEStronglyMeasurable (chartPi1 G) volume :=
  ⟨chartPi1 hG.mk, chartPi1_stronglyMeasurable hG.stronglyMeasurable_mk,
    chartPi1_ae_congr hG.ae_eq_mk⟩

/-! ## `L¹` and `L¹_loc` -/

theorem chartPi1_integrable {G : Chart d → ℂ} (hG : Integrable G) : Integrable (chartPi1 G) := by
  refine ⟨chartPi1_aestronglyMeasurable hG.1, ?_⟩
  set G' := hG.1.mk
  have hG' : Measurable fun z => ‖G' z‖ₑ := hG.1.stronglyMeasurable_mk.measurable.eNorm
  have hbound : ∫⁻ z, ‖chartPi1 G z‖ₑ ≤
      ENNReal.ofReal (3 * (Classical.choose exists_dipole_harmonic_bound) ^ 2) *
        (sphMeasure univ * ∫⁻ z, ‖G' z‖ₑ) := by
    have hc : ∫⁻ z, ‖chartPi1 G z‖ₑ = ∫⁻ z, ‖chartPi1 G' z‖ₑ :=
      lintegral_congr_ae ((chartPi1_ae_congr hG.1.ae_eq_mk).fun_comp fun w => ‖w‖ₑ)
    rw [hc, ← theoremJ_lintegral_sphereAverage hG', ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun z => chartPi1_enorm_le G' z
  have hfin : ∫⁻ z, ‖G' z‖ₑ < ∞ := by
    have hc : ∫⁻ z, ‖G z‖ₑ = ∫⁻ z, ‖G' z‖ₑ :=
      lintegral_congr_ae (hG.1.ae_eq_mk.fun_comp fun w => ‖w‖ₑ)
    rw [← hc]
    exact hG.2
  exact hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top (measure_lt_top _ _) hfin))

theorem theoremJ_pi1_locallyIntegrable : theoremJ_pi1_locallyIntegrable_statement := by
  intro d L g hL hg
  rw [locallyIntegrableOn_iff isOpen_ball.isLocallyClosed] at hg ⊢
  intro K hKs hK
  obtain ⟨ρ, hρL, hKρ⟩ := exists_lt_subset_ball hK.isClosed hKs
  have hsub : closedBall (0 : Chart d) ρ ⊆ ball 0 L := closedBall_subset_ball hρL
  have hgρ : IntegrableOn g (closedBall (0 : Chart d) ρ) :=
    hg _ hsub (isCompact_closedBall 0 ρ)
  set G := (closedBall (0 : Chart d) ρ).indicator g
  have hG : Integrable G := (integrable_indicator_iff measurableSet_closedBall).mpr hgρ
  have heq : EqOn (chartPi1 g) (chartPi1 G) K := by
    intro z hz
    have hz' : z ∈ closedBall (0 : Chart d) ρ := ball_subset_closedBall (hKρ hz)
    unfold chartPi1
    refine partialWave_congr_sphere 1 fun ω => ?_
    have hmem : ((z.1, ‖z.2‖ • (ω : Phys)) : Chart d) ∈ closedBall (0 : Chart d) ρ := by
      rw [mem_closedBall_zero_iff, chart_norm_sphere_point]
      exact mem_closedBall_zero_iff.mp hz'
    simp only [G, Set.indicator_of_mem hmem]
  exact ((chartPi1_integrable hG).integrableOn).congr_fun heq.symm hK.isClosed.measurableSet

end ThermalCrystals.Ground
