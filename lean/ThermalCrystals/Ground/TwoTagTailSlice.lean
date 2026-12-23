module

public import ThermalCrystals.Ground.TwoTagTailBasic
public import ThermalCrystals.Ground.OneHoleJetRadialAE
public import ThermalCrystals.Ground.PartialWaveLift
public import ThermalCrystals.Ground.MixedSobolevPointValue

/-! # The angular tail of a two-tag column on the slices of the second tag

`twoTagTail e u` is defined through the columns of the second tag. Here it is read pointwise: at
almost every `z` it is `u z` minus the partial waves of degrees below `e` of the slice
`x ↦ u (x, y)`, taken at `y` the second tag of `z`. The angular coefficients of these slices are
then read for almost every pair of a radius of the first tag and a place of the second.
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open ThermalCrystals.Ground.ColumnRegularity
open scoped Topology InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity

/-- The measure of the radius of the first tag and the place of the second. -/
abbrev radiusMeasure : Measure (ℝ × Phys) := ((volume : Measure ℝ).restrict (Ioi 0)).prod volume

/-- The point of the chart with the two tags `p.1` and `p.2`. -/
private def chart (p : Phys × Phys) : Euclid 6 := jointTagCoords.symm p

private theorem chart_continuous : Continuous chart := jointTagCoords.symm.continuous

private theorem chart_preserving :
    MeasurePreserving (fun p : Phys × Phys => chart p.swap)
      ((volume : Measure Phys).prod (volume : Measure Phys)) (volume : Measure (Euclid 6)) :=
  (MeasurePreserving.symm jointTagCoords.toHomeomorph.toMeasurableEquiv
    jointTagCoords_preserving).comp Measure.measurePreserving_swap

private theorem tagX_chart (x y : Phys) : tagX (chart (x, y)) = x :=
  tagX_jointTagCoords_symm x y

private theorem tagY_chart (x y : Phys) : tagY (chart (x, y)) = y :=
  tagY_jointTagCoords_symm x y

private theorem sphere_point_measurable :
    Measurable fun q : (ℝ × Phys) × sphere (0 : Phys) 1 =>
      chart (q.1.1 • (q.2 : Phys), q.1.2) :=
  chart_continuous.measurable.comp
    (((measurable_fst.comp measurable_fst).smul
      (measurable_subtype_coe.comp measurable_snd)).prodMk (measurable_snd.comp measurable_fst))

private theorem sphere_section_measurable (r : ℝ) (y : Phys) :
    Measurable fun ω : sphere (0 : Phys) 1 => chart (r • (ω : Phys), y) :=
  chart_continuous.measurable.comp
    ((measurable_subtype_coe.const_smul r).prodMk measurable_const)

private theorem ae_spheres_chart {P : Euclid 6 → Prop}
    (h : ∀ᵐ z ∂(volume : Measure (Euclid 6)), P z) :
    ∀ᵐ p ∂radiusMeasure, ∀ᵐ ω : sphere (0 : Phys) 1 ∂sphMeasure,
      P (chart (p.1 • (ω : Phys), p.2)) := by
  obtain ⟨N, sub, mN, zero⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  have out : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∉ N := by
    rw [ae_iff]
    simpa using zero
  have mN1 : Measurable (N.indicator (1 : Euclid 6 → ℝ≥0∞)) := measurable_one.indicator mN
  obtain ⟨F, hF⟩ : ∃ F : ℝ × Phys → ℝ≥0∞, F = fun p => ∫⁻ ω : sphere (0 : Phys) 1,
      N.indicator 1 (chart (p.1 • (ω : Phys), p.2)) ∂sphMeasure := ⟨_, rfl⟩
  have joint : Measurable fun q : (ℝ × Phys) × sphere (0 : Phys) 1 =>
      N.indicator (1 : Euclid 6 → ℝ≥0∞) (chart (q.1.1 • (q.2 : Phys), q.1.2)) :=
    mN1.comp sphere_point_measurable
  have mF : Measurable F := by
    rw [hF]
    exact joint.lintegral_prod_right'
  have iterated : ∀ᵐ y ∂(volume : Measure Phys),
      ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioi 0), F (r, y) = 0 := by
    have outside : ∀ᵐ q ∂(volume : Measure Phys).prod (volume : Measure Phys),
        chart q.swap ∉ N := chart_preserving.quasiMeasurePreserving.ae out
    filter_upwards [Measure.ae_ae_of_ae_prod outside] with y hy
    have hy' : ∀ᵐ x ∂(volume : Measure Phys), chart (x, y) ∉ N := hy
    filter_upwards [ae_sphere_of_ae hy'] with r hr
    have each : ∀ᵐ ω : sphere (0 : Phys) 1 ∂sphMeasure,
        N.indicator (1 : Euclid 6 → ℝ≥0∞) (chart (r • (ω : Phys), y)) = 0 :=
      hr.mono fun ω hω => indicator_of_notMem hω _
    rw [hF]
    exact (lintegral_congr_ae each).trans lintegral_zero
  have flipped : Measurable fun q : Phys × ℝ => F (q.2, q.1) :=
    mF.comp (measurable_snd.prodMk measurable_fst)
  have swapped : ∀ᵐ q ∂(volume : Measure Phys).prod ((volume : Measure ℝ).restrict (Ioi 0)),
      F (q.2, q.1) = 0 :=
    (Measure.ae_prod_iff_ae_ae
      (show MeasurableSet {q : Phys × ℝ | F (q.2, q.1) = 0} from
        flipped (measurableSet_singleton 0))).mpr iterated
  have product : ∀ᵐ p ∂radiusMeasure, F p = 0 :=
    (Measure.measurePreserving_swap (μ := (volume : Measure ℝ).restrict (Ioi 0))
      (ν := (volume : Measure Phys))).quasiMeasurePreserving.ae swapped
  filter_upwards [product] with p hp
  have mf : Measurable fun ω : sphere (0 : Phys) 1 =>
      N.indicator (1 : Euclid 6 → ℝ≥0∞) (chart (p.1 • (ω : Phys), p.2)) :=
    mN1.comp (sphere_section_measurable p.1 p.2)
  have vanish : ∫⁻ ω : sphere (0 : Phys) 1,
      N.indicator (1 : Euclid 6 → ℝ≥0∞) (chart (p.1 • (ω : Phys), p.2)) ∂sphMeasure = 0 := by
    rw [hF] at hp
    exact hp
  filter_upwards [(lintegral_eq_zero_iff mf).mp vanish] with ω hω
  by_contra bad
  have inside : chart (p.1 • (ω : Phys), p.2) ∈ N := sub bad
  rw [indicator_of_mem inside] at hω
  exact one_ne_zero hω

/-- What holds almost everywhere holds on almost every sphere of the first tag. -/
theorem ae_spheres {P : Euclid 6 → Prop} (h : ∀ᵐ z ∂(volume : Measure (Euclid 6)), P z) :
    ∀ᵐ p ∂radiusMeasure, ∀ᵐ ω : sphere (0 : Phys) 1 ∂sphMeasure,
      P (jointTagCoords.symm (p.1 • (ω : Phys), p.2)) :=
  ae_spheres_chart h

/-- What holds for almost every radius holds at almost every point of the lifted space. -/
theorem ae_lift (d : ℕ) {P : ℝ × Phys → Prop} (h : ∀ᵐ p ∂radiusMeasure, P p) :
    ∀ᵐ z ∂(volume : Measure (MixedSobolev.PartialWaveSpace d × Phys)), P (‖z.1‖, z.2) := by
  obtain ⟨N, sub, mN, zero⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  have out : ∀ᵐ p ∂radiusMeasure, p ∉ N := by
    rw [ae_iff]
    simpa using zero
  have iterated : ∀ᵐ y ∂(volume : Measure Phys),
      ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioi 0), (r, y) ∉ N := by
    have swapped := (Measure.measurePreserving_swap (μ := (volume : Measure Phys))
      (ν := (volume : Measure ℝ).restrict (Ioi 0))).quasiMeasurePreserving.ae out
    exact Measure.ae_ae_of_ae_prod swapped
  have lifted : ∀ᵐ y ∂(volume : Measure Phys),
      ∀ᵐ X ∂(volume : Measure (MixedSobolev.PartialWaveSpace d)), (‖X‖, y) ∉ N := by
    filter_upwards [iterated] with y hy
    exact ae_euclidean_norm_of_ae_radius (n := 2 * d + 3) (Q := fun r => (r, y) ∉ N)
      (Nat.succ_pos _) hy
  have point : Measurable fun q : Phys × MixedSobolev.PartialWaveSpace d => (‖q.2‖, q.1) :=
    measurable_snd.norm.prodMk measurable_fst
  have product : ∀ᵐ q ∂(volume : Measure Phys).prod (volume : Measure (MixedSobolev.PartialWaveSpace d)),
      (‖q.2‖, q.1) ∉ N :=
    (Measure.ae_prod_iff_ae_ae
      (show MeasurableSet {q : Phys × MixedSobolev.PartialWaveSpace d | (‖q.2‖, q.1) ∉ N} from
        (point mN).compl)).mpr lifted
  have back := (Measure.measurePreserving_swap (μ := (volume : Measure (MixedSobolev.PartialWaveSpace d)))
    (ν := (volume : Measure Phys))).quasiMeasurePreserving.ae product
  rw [Measure.volume_eq_prod]
  filter_upwards [back] with z hz
  by_contra bad
  exact hz (sub bad)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

/-- The integral over the sphere of a family of columns is the integral of its values. -/
private theorem sphere_integral_slice (k : SphIdx) (V : sphere (0 : Phys) 1 → Column 3 H)
    (v : sphere (0 : Phys) 1 × Phys → H) (hV : MemLp V 2 sphMeasure) (hv : StronglyMeasurable v)
    (rep : ∀ᵐ ω ∂sphMeasure, ⇑(V ω) =ᵐ[volume] fun y => v (ω, y)) :
    ⇑(∫ ω : sphere (0 : Phys) 1, Yk k ω • V ω ∂sphMeasure : Column 3 H) =ᵐ[volume]
      fun y => ∫ ω : sphere (0 : Phys) 1, Yk k ω • v (ω, y) ∂sphMeasure := by
  have mv : MemLp v 2 (sphMeasure.prod (volume : Measure Phys)) := by
    refine (memLp_two_iff_lintegral hv.aestronglyMeasurable).mpr ?_
    rw [lintegral_prod _ (hv.eNorm.pow_const 2).aemeasurable]
    have slice : ∀ᵐ ω ∂sphMeasure,
        ∫⁻ y, ‖v (ω, y)‖ₑ ^ 2 = ENNReal.ofReal (‖V ω‖ ^ 2) := by
      filter_upwards [rep] with ω h
      have value : ∫⁻ y, ‖v (ω, y)‖ₑ ^ 2 = ∫⁻ y, ‖(V ω : Phys → H) y‖ₑ ^ 2 :=
        lintegral_congr_ae (h.mono fun y hy => by simp only [hy])
      rw [value, lintegral_enorm_sq_eq (Lp.memLp (V ω)), Lp.toLp_coeFn]
    rw [lintegral_congr_ae slice]
    exact ((memLp_two_iff_integrable_sq_norm hV.aestronglyMeasurable).mp hV).lintegral_lt_top
  have value : Integrable (fun ω : sphere (0 : Phys) 1 => Yk k ω • V ω) sphMeasure :=
    integrable_Yk_smul k (integrable_of_memLp_sphere hV)
  have joint (E : Set Phys) (hE : (volume : Measure Phys) E < ⊤) :
      Integrable (fun p : sphere (0 : Phys) 1 × Phys => Yk k p.1 • v p)
        (sphMeasure.prod ((volume : Measure Phys).restrict E)) := by
    have : IsFiniteMeasure ((volume : Measure Phys).restrict E) :=
      ⟨by rwa [Measure.restrict_apply_univ]⟩
    have eq : sphMeasure.prod ((volume : Measure Phys).restrict E) =
        (sphMeasure.prod volume).restrict (univ ×ˢ E) := by
      simpa only [Measure.restrict_univ] using
        Measure.prod_restrict (μ := sphMeasure) (ν := (volume : Measure Phys)) univ E
    have mr : MemLp v 2 (sphMeasure.prod ((volume : Measure Phys).restrict E)) := by
      rw [eq]
      exact mv.restrict _
    obtain ⟨C, hC⟩ := exists_bound_Yk k
    exact Integrable.bdd_smul (𝕜 := ℝ) (φ := fun p : sphere (0 : Phys) 1 × Phys => Yk k p.1)
      (mr.integrable one_le_two) C
      ((continuous_Yk k).comp
        (continuous_subtype_val.comp continuous_fst)).aestronglyMeasurable
      (Eventually.of_forall fun p => by simpa only [Real.norm_eq_abs] using hC p.1)
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun E _ hE => ?_) (fun E _ hE => ?_)
    fun E mE hE => ?_
  · exact integrableOn_Lp_of_measure_ne_top _ fact_one_le_two_ennreal.elim hE.ne
  · exact (joint E hE).integral_prod_right
  refine ext_inner_left ℂ fun b => ?_
  have left : ⟪b, ∫ y in E,
        (∫ ω : sphere (0 : Phys) 1, Yk k ω • V ω ∂sphMeasure : Column 3 H) y⟫_ℂ =
      ⟪indicatorConstLp 2 mE hE.ne b, ∫ ω : sphere (0 : Phys) 1, Yk k ω • V ω ∂sphMeasure⟫_ℂ :=
    (L2.inner_indicatorConstLp_eq_inner_setIntegral ℂ mE hE.ne b _).symm
  have swap : (∫ y in E, ∫ ω : sphere (0 : Phys) 1, Yk k ω • v (ω, y) ∂sphMeasure) =
      ∫ ω : sphere (0 : Phys) 1, (∫ y in E, Yk k ω • v (ω, y)) ∂sphMeasure :=
    (integral_integral_swap (f := fun (ω : sphere (0 : Phys) 1) (y : Phys) => Yk k ω • v (ω, y))
      (joint E hE)).symm
  have inner' : Integrable
      (fun ω : sphere (0 : Phys) 1 => ∫ y in E, Yk k ω • v (ω, y)) sphMeasure :=
    (joint E hE).integral_prod_left
  rw [left, swap, ← integral_inner inner']
  refine (integral_inner (𝕜 := ℂ) value (indicatorConstLp 2 mE hE.ne b)).symm.trans ?_
  apply integral_congr_ae
  filter_upwards [rep] with ω h
  have move : ⟪indicatorConstLp 2 mE hE.ne b, Yk k ω • V ω⟫_ℂ =
      Yk k ω • ⟪indicatorConstLp 2 mE hE.ne b, V ω⟫_ℂ :=
    (innerSL ℂ (indicatorConstLp 2 mE hE.ne b)).map_smul_of_tower (Yk k (ω : Phys)) (V ω)
  have pull : ⟪b, ∫ y in E, Yk k ω • v (ω, y)⟫_ℂ =
      Yk k ω • ⟪b, ∫ y in E, v (ω, y)⟫_ℂ := by
    rw [integral_smul]
    exact (innerSL ℂ b).map_smul_of_tower (Yk k (ω : Phys)) (∫ y in E, v (ω, y))
  rw [move, pull, L2.inner_indicatorConstLp_eq_inner_setIntegral ℂ mE hE.ne b (V ω),
    integral_congr_ae (ae_restrict_of_ae h)]

private theorem coeFn_sum_column {ι : Type*} (s : Finset ι) (f : ι → Column 3 H) :
    ⇑(∑ i ∈ s, f i) =ᵐ[volume] fun y => ∑ i ∈ s, f i y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero H 2 _
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (f i) (∑ j ∈ s, f j), ih] with y a b
    rw [a, Pi.add_apply, b]

/-- The angular coefficient of a slice is jointly measurable in the radius and the second tag. -/
private theorem measurable_slice_coeff (k : SphIdx) {f : Euclid 6 → H} (hf : StronglyMeasurable f) :
    StronglyMeasurable fun p : ℝ × Phys => angCoeff k (fun x => f (chart (x, p.2))) p.1 := by
  have weight : StronglyMeasurable fun q : (ℝ × Phys) × sphere (0 : Phys) 1 => Yk k q.2 :=
    (((continuous_Yk k).comp (continuous_subtype_val.comp continuous_snd)).measurable
      ).stronglyMeasurable
  have value : StronglyMeasurable fun q : (ℝ × Phys) × sphere (0 : Phys) 1 =>
      f (chart (q.1.1 • (q.2 : Phys), q.1.2)) := hf.comp_measurable sphere_point_measurable
  have joint : StronglyMeasurable fun q : (ℝ × Phys) × sphere (0 : Phys) 1 =>
      Yk k q.2 • f (chart (q.1.1 • (q.2 : Phys), q.1.2)) := weight.smul value
  have integrated := StronglyMeasurable.integral_prod_right' (ν := sphMeasure)
    (f := fun q : (ℝ × Phys) × sphere (0 : Phys) 1 =>
      Yk k q.2 • f (chart (q.1.1 • (q.2 : Phys), q.1.2))) joint
  exact integrated

/-- The partial wave of a slice, as a function on the chart. -/
private theorem measurable_slice_wave (d : ℕ) {f : Euclid 6 → H} (hf : StronglyMeasurable f) :
    StronglyMeasurable fun z : Euclid 6 =>
      partialWave d (fun x => f (chart (x, tagY z))) (tagX z) := by
  have term (i : Fin (2 * d + 1)) : StronglyMeasurable fun z : Euclid 6 =>
      Yk ⟨d, i⟩ (‖tagX z‖⁻¹ • tagX z) •
        angCoeff ⟨d, i⟩ (fun x => f (chart (x, tagY z))) ‖tagX z‖ := by
    have direction : Measurable fun z : Euclid 6 => Yk ⟨d, i⟩ (‖tagX z‖⁻¹ • tagX z) :=
      (continuous_Yk _).measurable.comp (measurable_unitDir.comp tagX.continuous.measurable)
    have point : Measurable fun z : Euclid 6 => (‖tagX z‖, tagY z) :=
      tagX.continuous.norm.measurable.prodMk tagY.continuous.measurable
    obtain ⟨G, hG⟩ : ∃ G : ℝ × Phys → H,
        G = fun p => angCoeff ⟨d, i⟩ (fun x => f (chart (x, p.2))) p.1 := ⟨_, rfl⟩
    have base : StronglyMeasurable G := by
      rw [hG]
      exact measurable_slice_coeff ⟨d, i⟩ hf
    have value : (fun z : Euclid 6 =>
        angCoeff ⟨d, i⟩ (fun x => f (chart (x, tagY z))) ‖tagX z‖) =
        fun z => G (‖tagX z‖, tagY z) := by
      rw [hG]
    have coefficient : StronglyMeasurable fun z : Euclid 6 =>
        angCoeff ⟨d, i⟩ (fun x => f (chart (x, tagY z))) ‖tagX z‖ := by
      rw [value]
      exact base.comp_measurable point
    exact direction.stronglyMeasurable.smul coefficient
  exact Finset.stronglyMeasurable_fun_sum Finset.univ
    (f := fun (i : Fin (2 * d + 1)) (z : Euclid 6) => Yk ⟨d, i⟩ (‖tagX z‖⁻¹ • tagX z) •
      angCoeff ⟨d, i⟩ (fun x => f (chart (x, tagY z))) ‖tagX z‖) fun i _ => term i

-- the real structure in which `twoTagTail` is defined
attribute [local instance] InnerProductSpace.complexToReal

private theorem curry_slice (u : Column 6 H) :
    ∀ᵐ x ∂(volume : Measure Phys), ⇑(tagCurry H u x) =ᵐ[volume] fun y => u (chart (x, y)) :=
  tagCurry_ae_eq_slice u

/-- The partial waves of a curried column, read on the slices of the second tag. -/
private theorem partialWave_tagCurry (d : ℕ) (u : Column 6 H) {f : Euclid 6 → H}
    (hf : StronglyMeasurable f)
    (slices : ∀ᵐ x ∂(volume : Measure Phys),
      ⇑(tagCurry H u x) =ᵐ[volume] fun y => f (chart (x, y))) :
    ∀ᵐ x ∂(volume : Measure Phys), ⇑(partialWave d (tagCurry H u) x) =ᵐ[volume]
      fun y => partialWave d (fun x' => f (chart (x', y))) x := by
  have square := (memLp_two_iff_lintegral (Lp.aestronglyMeasurable (tagCurry H u))).mp
    (Lp.memLp (tagCurry H u))
  have radial : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), ∀ i : Fin (2 * d + 1),
      ⇑(angCoeff ⟨d, i⟩ (tagCurry H u) r) =ᵐ[volume]
        fun y => angCoeff ⟨d, i⟩ (fun x' => f (chart (x', y))) r := by
    filter_upwards [ae_memLp_sphereSlice (Lp.stronglyMeasurable (tagCurry H u)) square,
      ae_sphere_of_ae slices] with r mem rep i
    have point : Measurable fun p : sphere (0 : Phys) 1 × Phys => (r • (p.1 : Phys), p.2) :=
      ((measurable_subtype_coe.comp measurable_fst).const_smul r).prodMk measurable_snd
    have joint : StronglyMeasurable fun p : sphere (0 : Phys) 1 × Phys =>
        f (chart (r • (p.1 : Phys), p.2)) :=
      hf.comp_measurable (chart_continuous.measurable.comp point)
    exact sphere_integral_slice ⟨d, i⟩ (fun ω => tagCurry H u (r • (ω : Phys)))
      (fun p => f (chart (r • (p.1 : Phys), p.2))) mem joint rep
  filter_upwards [ae_of_ae_radius radial] with x hx
  have each (i : Fin (2 * d + 1)) :
      ⇑(Yk ⟨d, i⟩ (‖x‖⁻¹ • x) • angCoeff ⟨d, i⟩ (tagCurry H u) ‖x‖) =ᵐ[volume]
        fun y => Yk ⟨d, i⟩ (‖x‖⁻¹ • x) •
          angCoeff ⟨d, i⟩ (fun x' => f (chart (x', y))) ‖x‖ := by
    filter_upwards [Lp.coeFn_smul (Yk ⟨d, i⟩ (‖x‖⁻¹ • x))
      (angCoeff ⟨d, i⟩ (tagCurry H u) ‖x‖), hx i] with y a b
    exact a.trans (congrArg _ b)
  have total := coeFn_sum_column Finset.univ fun i : Fin (2 * d + 1) =>
    Yk ⟨d, i⟩ (‖x‖⁻¹ • x) • angCoeff ⟨d, i⟩ (tagCurry H u) ‖x‖
  filter_upwards [total, ae_all_iff.mpr each] with y a b
  exact a.trans (Finset.sum_congr rfl fun i _ => b i)

private theorem sphere_integrable_chart {f : Euclid 6 → H} (hf : StronglyMeasurable f)
    (finite : ∫⁻ z, ‖f z‖ₑ ^ 2 ≠ ∞) : ∀ᵐ p ∂radiusMeasure,
    Integrable (fun ω : sphere (0 : Phys) 1 => f (chart (p.1 • (ω : Phys), p.2)))
      sphMeasure := by
  have square : Measurable fun z : Euclid 6 => ‖f z‖ₑ ^ 2 := hf.eNorm.pow_const 2
  obtain ⟨I, hI⟩ : ∃ I : ℝ × Phys → ℝ≥0∞, I = fun p => ∫⁻ ω : sphere (0 : Phys) 1,
      ‖f (chart (p.1 • (ω : Phys), p.2))‖ₑ ^ 2 ∂sphMeasure := ⟨_, rfl⟩
  have joint : Measurable fun q : (ℝ × Phys) × sphere (0 : Phys) 1 =>
      ‖f (chart (q.1.1 • (q.2 : Phys), q.1.2))‖ₑ ^ 2 := square.comp sphere_point_measurable
  have mI : Measurable I := by
    rw [hI]
    exact joint.lintegral_prod_right'
  have mG : Measurable fun p : ℝ × Phys => ENNReal.ofReal (p.1 ^ 2) * I p :=
    (ENNReal.measurable_ofReal.comp (measurable_fst.pow_const 2)).mul mI
  have flat : Measurable fun q : Phys × Phys => ‖f (chart q.swap)‖ₑ ^ 2 :=
    square.comp chart_preserving.measurable
  have total : ∫⁻ p, ENNReal.ofReal (p.1 ^ 2) * I p ∂radiusMeasure =
      ∫⁻ z, ‖f z‖ₑ ^ 2 := by
    have radial (y : Phys) : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * I (r, y) =
        ∫⁻ x, ‖f (chart (x, y))‖ₑ ^ 2 := by
      have slice : Measurable fun x : Phys => ‖f (chart (x, y))‖ₑ ^ 2 :=
        square.comp (chart_continuous.measurable.comp (measurable_id.prodMk measurable_const))
      rw [hI]
      exact (lintegral_polar_radial slice).symm
    have first : ∫⁻ p, ENNReal.ofReal (p.1 ^ 2) * I p ∂radiusMeasure =
        ∫⁻ y, ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * I (r, y) :=
      lintegral_prod_symm _ mG.aemeasurable
    have second : ∫⁻ q, ‖f (chart q.swap)‖ₑ ^ 2
          ∂(volume : Measure Phys).prod (volume : Measure Phys) =
        ∫⁻ y, ∫⁻ x, ‖f (chart (x, y))‖ₑ ^ 2 := lintegral_prod _ flat.aemeasurable
    have third : ∫⁻ q, ‖f (chart q.swap)‖ₑ ^ 2
          ∂(volume : Measure Phys).prod (volume : Measure Phys) = ∫⁻ z, ‖f z‖ₑ ^ 2 :=
      chart_preserving.lintegral_comp square
    rw [first, ← third, second]
    exact lintegral_congr radial
  have bounded : ∫⁻ p, ENNReal.ofReal (p.1 ^ 2) * I p ∂radiusMeasure ≠ ∞ := by
    rw [total]
    exact finite
  have positive : ∀ᵐ p ∂radiusMeasure, 0 < p.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [ae_lt_top mG bounded, positive] with p hp p0
  have weight : ENNReal.ofReal (p.1 ^ 2) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact pow_pos p0 2
  have small : ∫⁻ ω : sphere (0 : Phys) 1,
      ‖f (chart (p.1 • (ω : Phys), p.2))‖ₑ ^ 2 ∂sphMeasure < ∞ := by
    have value : I p < ∞ := by
      by_contra h
      rw [not_lt, top_le_iff] at h
      rw [h, ENNReal.mul_top weight] at hp
      exact lt_irrefl _ hp
    rw [hI] at value
    exact value
  have piece : StronglyMeasurable fun ω : sphere (0 : Phys) 1 =>
      f (chart (p.1 • (ω : Phys), p.2)) :=
    hf.comp_measurable (sphere_section_measurable p.1 p.2)
  exact integrable_of_memLp_sphere
    ((memLp_two_iff_lintegral piece.aestronglyMeasurable).mpr small)

theorem sphere_integrable (u : Column 6 H) : ∀ᵐ p ∂radiusMeasure,
    Integrable (fun ω : sphere (0 : Phys) 1 => u (jointTagCoords.symm (p.1 • (ω : Phys), p.2)))
      sphMeasure :=
  sphere_integrable_chart (Lp.stronglyMeasurable u)
    ((memLp_two_iff_lintegral (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)).ne

/-- The values of a difference with a finite sum in `L²`. -/
private theorem values_sub_sum {E : Type*} [NormedAddCommGroup E]
    (a : Lp E 2 (volume : Measure Phys))
    (b : ℕ → Lp E 2 (volume : Measure Phys)) (t : Finset ℕ)
    {c : Lp E 2 (volume : Measure Phys)} (h : c = a - ∑ d ∈ t, b d) :
    ∀ᵐ x ∂(volume : Measure Phys), c x = a x - ∑ d ∈ t, b d x := by
  rw [h]
  filter_upwards [Lp.coeFn_sub a (∑ d ∈ t, b d), Lp.coeFn_finsetSum t b] with x u v
  rw [u, Pi.sub_apply, v, Finset.sum_apply]

private theorem tail_slice_chart (e : ℕ) (u : Column 6 H) {f g : Euclid 6 → H}
    (hf : StronglyMeasurable f) (hg : AEStronglyMeasurable g volume)
    (whole : ∀ᵐ x ∂(volume : Measure Phys),
      ⇑(tagCurry H u x) =ᵐ[volume] fun y => f (chart (x, y)))
    (tail : ∀ᵐ x ∂(volume : Measure Phys),
      ⇑(tagCurry H (twoTagTail e u) x) =ᵐ[volume] fun y => g (chart (x, y))) :
    g =ᵐ[volume] fun z => f z -
      ∑ d ∈ Finset.range e, partialWave d (fun x => f (chart (x, tagY z))) (tagX z) := by
  have sum : StronglyMeasurable fun z : Euclid 6 =>
      ∑ d ∈ Finset.range e, partialWave d (fun x => f (chart (x, tagY z))) (tagX z) :=
    Finset.stronglyMeasurable_fun_sum (Finset.range e)
      (f := fun (d : ℕ) (z : Euclid 6) => partialWave d (fun x => f (chart (x, tagY z))) (tagX z))
      fun d _ => measurable_slice_wave d hf
  have waves : ∀ᵐ x ∂(volume : Measure Phys), ∀ d,
      ⇑(angularProj d (tagCurry H u) x) =ᵐ[volume]
        fun y => partialWave d (fun x' => f (chart (x', y))) x := by
    refine ae_all_iff.mpr fun d => ?_
    filter_upwards [coeFn_angularProj d (tagCurry H u),
      partialWave_tagCurry d u hf whole] with x a b
    rw [a]
    exact b
  have total : angularTail e (tagCurry H u) =
      tagCurry H u - ∑ d ∈ Finset.range e, angularProj d (tagCurry H u) := by
    simp only [angularTail, sub_apply, one_apply_eq_self, sum_apply]
  have curried : tagCurry H (twoTagTail e u) =
      tagCurry H u - ∑ d ∈ Finset.range e, angularProj d (tagCurry H u) :=
    (tagCurry_twoTagTail e u).trans total
  have split : ∀ᵐ x ∂(volume : Measure Phys), tagCurry H (twoTagTail e u) x =
      tagCurry H u x - ∑ d ∈ Finset.range e, angularProj d (tagCurry H u) x :=
    values_sub_sum (tagCurry H u) (fun d => angularProj d (tagCurry H u)) (Finset.range e) curried
  refine ae_eq_of_ae_slices hg (hf.aestronglyMeasurable.sub sum.aestronglyMeasurable) ?_
  filter_upwards [split, waves, whole, tail] with x total' wave hw ht
  have point : ∀ᵐ y ∂(volume : Measure Phys), g (chart (x, y)) = f (chart (x, y)) -
      ∑ d ∈ Finset.range e, partialWave d (fun x' => f (chart (x', y))) x := by
    filter_upwards [hw, ht, ae_all_iff.mpr wave,
      Lp.coeFn_sub (tagCurry H u x) (∑ d ∈ Finset.range e, angularProj d (tagCurry H u) x),
      coeFn_sum_column (Finset.range e) fun d => angularProj d (tagCurry H u) x]
      with y a b c h k
    rw [← b, total', h, Pi.sub_apply, a, k]
    exact congrArg _ (Finset.sum_congr rfl fun d _ => c d)
  refine point.mono fun y hy => ?_
  change g (chart (x, y)) = f (chart (x, y)) - ∑ d ∈ Finset.range e,
    partialWave d (fun x' => f (chart (x', tagY (chart (x, y))))) (tagX (chart (x, y)))
  rw [tagX_chart, tagY_chart]
  exact hy

/-- **The angular tail on the slices of the second tag.** -/
theorem twoTagTail_slice (e : ℕ) (u : Column 6 H) :
    ∀ᵐ z ∂(volume : Measure (Euclid 6)), twoTagTail e u z = u z -
      ∑ d ∈ Finset.range e,
        partialWave d (fun x => u (jointTagCoords.symm (x, tagY z))) (tagX z) :=
  tail_slice_chart e u (Lp.stronglyMeasurable u) (Lp.aestronglyMeasurable _) (curry_slice u)
    (curry_slice (twoTagTail e u))

private theorem mode_slice_chart (e : ℕ) (k : SphIdx) {f g h : Euclid 6 → H}
    (mode : ∀ᵐ z ∂(volume : Measure (Euclid 6)),
      g z - h z = partialWave e (fun x => f (chart (x, tagY z))) (tagX z)) :
    ∀ᵐ p ∂radiusMeasure,
      angCoeff k (fun x => g (chart (x, p.2)) - h (chart (x, p.2))) p.1 =
        if k.1 = e then angCoeff k (fun x => f (chart (x, p.2))) p.1 else 0 := by
  have positive : ∀ᵐ p ∂radiusMeasure, 0 < p.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [ae_spheres_chart mode, positive] with p hp p0
  rw [← angCoeff_partialWave k e _ p0]
  refine integral_congr_ae (hp.mono fun ω hω => ?_)
  rw [tagX_chart, tagY_chart] at hω
  exact congrArg _ hω

/-- **The angular coefficients of the part of degree `e`.** -/
theorem angCoeff_mode_slice (e : ℕ) (k : SphIdx) (u : Column 6 H) : ∀ᵐ p ∂radiusMeasure,
    angCoeff k (fun x => twoTagTail e u (jointTagCoords.symm (x, p.2)) -
        twoTagTail (e + 1) u (jointTagCoords.symm (x, p.2))) p.1 =
      if k.1 = e then angCoeff k (fun x => u (jointTagCoords.symm (x, p.2))) p.1 else 0 := by
  have mode : ∀ᵐ z ∂(volume : Measure (Euclid 6)),
      twoTagTail e u z - twoTagTail (e + 1) u z =
        partialWave e (fun x => u (chart (x, tagY z))) (tagX z) := by
    have first : ∀ᵐ z ∂(volume : Measure (Euclid 6)), twoTagTail e u z = u z -
        ∑ d ∈ Finset.range e, partialWave d (fun x => u (chart (x, tagY z))) (tagX z) :=
      twoTagTail_slice e u
    have next : ∀ᵐ z ∂(volume : Measure (Euclid 6)), twoTagTail (e + 1) u z = u z -
        ∑ d ∈ Finset.range (e + 1),
          partialWave d (fun x => u (chart (x, tagY z))) (tagX z) :=
      twoTagTail_slice (e + 1) u
    filter_upwards [first, next] with z a b
    rw [a, b, Finset.sum_range_succ]
    abel
  exact mode_slice_chart e k mode

end ThermalCrystals.Ground.LiftRegularity
