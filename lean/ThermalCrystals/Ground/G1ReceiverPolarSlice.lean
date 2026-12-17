import Mathlib.MeasureTheory.Integral.Prod
import ThermalCrystals.Ground.G1RungTwoPhysicalRowsStatements

/-! # Joint angular-receiver slices of the same shell representatives -/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped ENNReal

namespace ThermalCrystals.Ground

private theorem g1_ae_polar_prod_memLp_strong {H : Type*} [NormedAddCommGroup H]
    {ν : Measure Phys} [SFinite ν] {f : Phys × Phys → H}
    (hsm : StronglyMeasurable f) (hf : MemLp f 2 ((volume : Measure Phys).prod ν)) :
    ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioi (0 : ℝ)),
      MemLp (fun z : sphere (0 : Phys) 1 × Phys => f (r • (z.1 : Phys), z.2)) 2
        (sphMeasure.prod ν) := by
  let F (z : Phys × Phys) := ‖f z‖ₑ ^ (2 : ℕ)
  let G (x : Phys) := ∫⁻ y, F (x,y) ∂ν
  have hF : Measurable F := hsm.enorm.pow_const 2
  have hG : Measurable G := hF.lintegral_prod_right'
  have hfin : (∫⁻ x, G x) < ∞ := by
    change (∫⁻ x, ∫⁻ y, F (x,y) ∂ν) < ∞
    rw [← lintegral_prod F hF.aemeasurable]
    exact (memLp_two_iff_lintegral hf.aestronglyMeasurable).mp hf
  rw [lintegral_polar_radial hG] at hfin
  have hm : Measurable fun r : ℝ => ENNReal.ofReal (r ^ 2) *
      ∫⁻ ω : sphere (0 : Phys) 1, G (r • (ω : Phys)) ∂sphMeasure :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)).mul
      ((hG.comp measurable_smul_sphere).lintegral_prod_right')
  filter_upwards [ae_lt_top' hm.aemeasurable hfin.ne, ae_restrict_mem measurableSet_Ioi]
    with r hr hr0
  have hr2 : ENNReal.ofReal (r ^ 2) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact pow_pos hr0 2
  have hmass : (∫⁻ ω : sphere (0 : Phys) 1, G (r • (ω : Phys)) ∂sphMeasure) < ∞ := by
    by_contra h
    rw [not_lt, top_le_iff] at h
    rw [h, ENNReal.mul_top hr2] at hr
    exact lt_irrefl _ hr
  let e (z : sphere (0 : Phys) 1 × Phys) := (r • (z.1 : Phys), z.2)
  have he : Measurable e :=
    ((measurable_subtype_coe.comp measurable_fst).const_smul r).prodMk measurable_snd
  apply (memLp_two_iff_lintegral (hsm.comp_measurable he).aestronglyMeasurable).2
  change (∫⁻ z, F (e z) ∂sphMeasure.prod ν) < ∞
  have hprod : (∫⁻ z, F (e z) ∂sphMeasure.prod ν) =
      (∫⁻ ω : sphere (0 : Phys) 1, G (r • (ω : Phys)) ∂sphMeasure) :=
    lintegral_prod (μ := sphMeasure) (ν := ν) (fun z => F (e z)) (hF.comp he).aemeasurable
  exact hprod.trans_lt hmass

/-- A null change on the physical product is a null change jointly in
angle and receiver at almost every positive radius. -/
theorem g1_ae_polar_prod_of_ae {ν : Measure Phys} [SFinite ν] {P : Phys × Phys → Prop}
    (hP : ∀ᵐ z ∂(volume : Measure Phys).prod ν, P z) :
    ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioi (0 : ℝ)),
      ∀ᵐ z : sphere (0 : Phys) 1 × Phys ∂sphMeasure.prod ν, P (r • (z.1 : Phys), z.2) := by
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hP)
  let F := N.indicator (1 : Phys × Phys → ℝ≥0∞)
  let G (x : Phys) := ∫⁻ y, F (x,y) ∂ν
  have hF : Measurable F := measurable_one.indicator hNm
  have hG : Measurable G := hF.lintegral_prod_right'
  have h0 : (∫⁻ x, G x) = 0 := by
    change (∫⁻ x, ∫⁻ y, F (x,y) ∂ν) = 0
    rw [← lintegral_prod F hF.aemeasurable]
    change (∫⁻ z, N.indicator (1 : Phys × Phys → ℝ≥0∞) z ∂(volume : Measure Phys).prod ν) = 0
    rw [lintegral_indicator_one hNm, hN0]
  rw [lintegral_polar_radial hG] at h0
  have hm : Measurable fun r : ℝ => ENNReal.ofReal (r ^ 2) *
      ∫⁻ ω : sphere (0 : Phys) 1, G (r • (ω : Phys)) ∂sphMeasure :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)).mul
      ((hG.comp measurable_smul_sphere).lintegral_prod_right')
  filter_upwards [(lintegral_eq_zero_iff' hm.aemeasurable).1 h0,
    ae_restrict_mem measurableSet_Ioi] with r hr hr0
  have hr2 : ENNReal.ofReal (r ^ 2) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact pow_pos hr0 2
  let e (z : sphere (0 : Phys) 1 × Phys) := (r • (z.1 : Phys), z.2)
  have he : Measurable e :=
    ((measurable_subtype_coe.comp measurable_fst).const_smul r).prodMk measurable_snd
  have hprod : (∫⁻ z, F (e z) ∂sphMeasure.prod ν) =
      (∫⁻ ω : sphere (0 : Phys) 1, G (r • (ω : Phys)) ∂sphMeasure) :=
    lintegral_prod (μ := sphMeasure) (ν := ν) (fun z => F (e z)) (hF.comp he).aemeasurable
  have hmass : (∫⁻ z, F (e z) ∂sphMeasure.prod ν) = 0 := by
    refine hprod.trans ?_
    simpa only [Pi.zero_apply, mul_eq_zero, hr2, false_or] using hr
  filter_upwards [(lintegral_eq_zero_iff (hF.comp he)).1 hmass] with z hz
  by_contra hbad
  have hmem : e z ∈ N := hNsub hbad
  simp [F, indicator_of_mem hmem] at hz

/-- Polar slices retain `L²` on the original joint representative. -/
theorem g1_ae_polar_prod_memLp {H : Type*} [NormedAddCommGroup H]
    {ν : Measure Phys} [SFinite ν] {f : Phys × Phys → H}
    (hf : MemLp f 2 ((volume : Measure Phys).prod ν)) :
    ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioi (0 : ℝ)),
      MemLp (fun z : sphere (0 : Phys) 1 × Phys => f (r • (z.1 : Phys), z.2)) 2
        (sphMeasure.prod ν) := by
  let f' := hf.aestronglyMeasurable.mk f
  have hEq : f =ᵐ[(volume : Measure Phys).prod ν] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hsm : StronglyMeasurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hf' : MemLp f' 2 ((volume : Measure Phys).prod ν) := hf.ae_eq hEq
  have hEqPolar : ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioi (0 : ℝ)),
      (fun z : sphere (0 : Phys) 1 × Phys => f (r • (z.1 : Phys), z.2)) =ᵐ[sphMeasure.prod ν]
        (fun z : sphere (0 : Phys) 1 × Phys => f' (r • (z.1 : Phys), z.2)) :=
    g1_ae_polar_prod_of_ae (P := fun z => f z = f' z) hEq
  filter_upwards [g1_ae_polar_prod_memLp_strong hsm hf', hEqPolar] with r hr he
  exact hr.ae_eq (Filter.EventuallyEq.symm he)

/-- The a.e. polar slice of a shell row is `L²` as a
function of angle and receiver together. This does not choose a new
representative on individual spheres. -/
theorem g1_ae_polar_prod_memLp_shell {H : Type*} [NormedAddCommGroup H]
    {Y : Set Phys} (hY : MeasurableSet Y) {t : ℝ} (ht : 0 < t)
    {f : Phys × Phys → H} (hf : MemLp f 2 (volume.restrict (g1RungTwoAnnulus t ×ˢ Y))) :
    ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioo (t/2) (2*t)),
      MemLp (fun z : sphere (0 : Phys) 1 × Phys => f (r • (z.1 : Phys), z.2)) 2
        (sphMeasure.prod ((volume : Measure Phys).restrict Y)) := by
  let A := g1RungTwoAnnulus t
  let W := A ×ˢ Y
  have hA : MeasurableSet A :=
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).measurableSet
  have hW : MeasurableSet W := hA.prod hY
  have hcut : MemLp (W.indicator f) 2 ((volume : Measure Phys).prod volume) := by
    rw [← Measure.volume_eq_prod Phys Phys]
    exact (memLp_indicator_iff_restrict hW.nullMeasurableSet).2 hf
  have h := g1_ae_polar_prod_memLp hcut
  have hsub : Ioo (t/2) (2*t) ⊆ Ioi (0 : ℝ) := fun r hr => (half_pos ht).trans hr.1
  filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) h,
    ae_restrict_mem measurableSet_Ioo] with r hr hir
  let ν := (volume : Measure Phys).restrict Y
  have hr' : MemLp (fun z : sphere (0 : Phys) 1 × Phys =>
      W.indicator f (r • (z.1 : Phys), z.2)) 2 (sphMeasure.prod ν) :=
    hr.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  refine hr'.ae_eq ?_
  have hy : ∀ᵐ z ∂(sphMeasure.prod ν), z.2 ∈ Y :=
    (Measure.ae_prod_iff_ae_ae (measurable_snd hY)).2
      (Eventually.of_forall fun _ => ae_restrict_mem hY)
  filter_upwards [hy] with z hz
  have hr0 := (half_pos ht).trans hir.1
  have hx : r • (z.1 : Phys) ∈ A := by
    change t / 2 < ‖r • (z.1 : Phys)‖ ∧ ‖r • (z.1 : Phys)‖ < 2*t
    rw [norm_smul, Real.norm_of_nonneg hr0.le, norm_eq_of_mem_sphere z.1, mul_one]
    exact hir
  exact indicator_of_mem (show (r • (z.1 : Phys), z.2) ∈ W from ⟨hx,hz⟩) f

end ThermalCrystals.Ground
