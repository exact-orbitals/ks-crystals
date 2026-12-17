import ThermalCrystals.Ground.TheoremJBSourceIncrement
import ThermalCrystals.Ground.AngularProjection
import ThermalCrystals.Ground.TaggedCurry
import ThermalCrystals.SharedWardFrozenChart
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Theorem J (R-inst-B): the chart column on small spheres

* `ae_norm_of_ae`: an almost-everywhere property of the radius `r > 0` holds at `‖x‖` for almost
  every `x` of a finite-dimensional inner product space.
* `cellPoint_add_phys`, `continuous_cellPoint_phys`.
* `GroundCell.twoHoleChartColumn_stronglyMeasurable`.
* `GroundCell.lintegral_twoHoleChartColumn_lt_top`: on a product of physical balls whose reduced
  coordinates fit in a fundamental cube, the chart column is square integrable
  (`project_chart_preserving`, `lintegral_twoColumn`).
* `GroundCell.ae_sphere_memLp_twoHoleChartColumn`: for almost every receiver `y` of the ball and
  almost every radius `r < ρ`, the column `ω ↦ F(r ω, y)` is square integrable on the unit sphere.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport
open private hardyChartCube from ThermalCrystals.GibbsPairsHardy

/-! ## Radial null sets -/

section Radial
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- **Radial transfer of almost-everywhere properties.** -/
theorem ae_norm_of_ae (μ : Measure E) [μ.IsAddHaarMeasure] {P : ℝ → Prop}
    (hP : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), P r) : ∀ᵐ x ∂μ, P ‖x‖ := by
  set N := toMeasurable (volume.restrict (Ioi (0 : ℝ))) {r | ¬ P r}
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : volume.restrict (Ioi (0 : ℝ)) N = 0 := by
    rw [measure_toMeasurable]; exact ae_iff.1 hP
  have hsub : {r | ¬ P r} ⊆ N := subset_toMeasurable _ _
  have hk : ∀ k : ℕ, μ {x : E | ‖x‖ ∈ N ∩ Ioo 0 k} = 0 := by
    intro k
    let f : ℝ → ℝ := (N ∩ Ioo 0 k).indicator 1
    have hfm : MeasurableSet (N ∩ Ioo (0 : ℝ) k) := hNm.inter measurableSet_Ioo
    have hint := integral_fun_norm_addHaar μ f
    have hr : ∫ y in Ioi (0 : ℝ), y ^ (Module.finrank ℝ E - 1) • f y = 0 := by
      refine integral_eq_zero_of_ae ?_
      have : ∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))), y ∉ N := by
        rw [ae_iff]; simpa using hN0
      filter_upwards [this] with y hy
      simp [f, hy]
    rw [hr, smul_zero, smul_zero] at hint
    have hset : MeasurableSet {x : E | ‖x‖ ∈ N ∩ Ioo 0 k} := measurable_norm hfm
    have hfin : μ {x : E | ‖x‖ ∈ N ∩ Ioo 0 k} < ∞ := by
      refine (measure_mono fun x hx => ?_).trans_lt (measure_ball_lt_top (x := (0 : E)) (r := k))
      rw [mem_ball_zero_iff]; exact hx.2.2
    have e : (fun x : E => f ‖x‖) = {x : E | ‖x‖ ∈ N ∩ Ioo 0 k}.indicator 1 := by
      funext x; simp only [f, indicator, Pi.one_apply]; rfl
    rw [e, integral_indicator_one hset] at hint
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hint
    exact hint.resolve_right hfin.ne
  have hU : μ {x : E | ‖x‖ ∈ N ∩ Ioi 0} = 0 := by
    have : {x : E | ‖x‖ ∈ N ∩ Ioi 0} ⊆ ⋃ k : ℕ, {x : E | ‖x‖ ∈ N ∩ Ioo 0 k} := by
      intro x hx
      obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
      exact mem_iUnion.2 ⟨k, hx.1, hx.2, hk⟩
    exact measure_mono_null this (measure_iUnion_null hk)
  have h0 : μ {(0 : E)} = 0 := measure_singleton 0
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) (measure_union_null hU h0)
  by_cases hx0 : x = 0
  · exact Or.inr hx0
  · exact Or.inl ⟨hsub hx, norm_pos_iff.2 hx0⟩

/-- **Transfer to a product chart.** A measurable set of `(radius, receiver)` pairs that contains
almost every pair contains `(‖X‖, y)` for almost every `(X, y)`. -/
theorem ae_prod_norm_of_ae (μ : Measure E) [μ.IsAddHaarMeasure] [SFinite μ]
    {A : Set (ℝ × Phys)} (hA : MeasurableSet A)
    (h : ∀ᵐ y ∂(volume : Measure Phys), ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), (r, y) ∈ A) :
    ∀ᵐ z ∂(μ.prod (volume : Measure Phys)), (‖z.1‖, z.2) ∈ A := by
  have hm : MeasurableSet {z : E × Phys | (‖z.1‖, z.2) ∈ A} :=
    (measurable_norm.comp measurable_fst).prodMk measurable_snd hA
  have key := (Measure.ae_prod_mem_iff_ae_ae_mem (μ := μ) (ν := (volume : Measure Phys)) hm).2
  refine key ((Measure.ae_ae_comm (p := fun (X : E) (y : Phys) => (‖X‖, y) ∈ A) hm).2 ?_)
  filter_upwards [h] with y hy
  exact ae_norm_of_ae μ (P := fun r => (r, y) ∈ A) hy

end Radial

/-! ## Cell points -/

theorem cellPoint_eq_lift (S : Lattice) (x : Phys) : cellPoint S x = S.lift id x := rfl

theorem cellPoint_add_phys (S : Lattice) (x y : Phys) :
    cellPoint S (x + y) = cellPoint S x + cellPoint S y := by
  rw [cellPoint_eq_lift, cellPoint_eq_lift, cellPoint_eq_lift, lift_eq_toCoordCLM,
    lift_eq_toCoordCLM, lift_eq_toCoordCLM, map_add]
  funext a
  simp only [Pi.add_apply, AddCircle.coe_add]

theorem continuous_cellPoint_phys (S : Lattice) : Continuous (cellPoint S) := by
  have : cellPoint S = fun y => fun a => ((toCoordCLM S y a : ℝ) : UnitAddCircle) := by
    funext y; rw [cellPoint_eq_lift, lift_eq_toCoordCLM]
  rw [this]
  exact continuous_pi fun a => (AddCircle.continuous_mk' 1).comp
    ((continuous_apply a).comp (toCoordCLM S).continuous)

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)

theorem twoHoleChartColumn_stronglyMeasurable (hN : 2 ≤ M.q * l ^ 3) (c R : Phys) :
    StronglyMeasurable (E.twoHoleChartColumn hN c R) := by
  have hm : Measurable fun z : Phys × Phys =>
      (cellPoint (Λ.supercell l hl) c + cellPoint (Λ.supercell l hl) z.1,
        cellPoint (Λ.supercell l hl) R + cellPoint (Λ.supercell l hl) z.2) :=
    (continuous_const.add ((continuous_cellPoint_phys _).comp continuous_fst)).measurable.prodMk
      (continuous_const.add ((continuous_cellPoint_phys _).comp continuous_snd)).measurable
  exact (E.twoColumn_stronglyMeasurable hN).comp_measurable hm

/-- Membership in the fundamental chart centred at `c`. -/
private theorem mem_chartRegion (S : Lattice) {c u : Phys} {ρ : ℝ}
    (hfit : ‖toCoordCLM S‖ * ρ < 1 / 2) (hu : u ∈ ball c ρ) :
    u ∈ hardyChartRegion S (fun k => toCoord S c k - 1 / 2) := by
  have hT : ∀ y : Phys, toCoord S y = toCoordCLM S y := fun y => (toCoordCLM_apply S y).symm
  refine ⟨toCoord S u, ?_, fromCoord_toCoord S u⟩
  show ∀ k, toCoord S u k ∈ Ioc (toCoord S c k - 1 / 2) (toCoord S c k - 1 / 2 + 1)
  intro k
  have hd : |toCoordCLM S u k - toCoordCLM S c k| < 1 / 2 := by
    have h2 := (toCoordCLM S).le_opNorm (u - c)
    have e : toCoordCLM S (u - c) k = toCoordCLM S u k - toCoordCLM S c k := by
      rw [map_sub, Pi.sub_apply]
    have h3 : ‖u - c‖ < ρ := by rw [← dist_eq_norm]; exact hu
    calc |toCoordCLM S u k - toCoordCLM S c k| ≤ ‖toCoordCLM S‖ * ‖u - c‖ := by
          rw [← e, ← Real.norm_eq_abs]; exact (norm_le_pi_norm _ k).trans h2
      _ ≤ ‖toCoordCLM S‖ * ρ := mul_le_mul_of_nonneg_left h3.le (norm_nonneg _)
      _ < 1 / 2 := hfit
  rw [hT u, hT c]
  rw [abs_lt] at hd
  constructor <;> linarith

/-- **Local square integrability of the chart column.** -/
theorem lintegral_twoHoleChartColumn_lt_top (hN : 2 ≤ M.q * l ^ 3) (c R : Phys) {ρ : ℝ}
    (hfit : ‖toCoordCLM (Λ.supercell l hl)‖ * ρ < 1 / 2) :
    ∫⁻ z in ball (0 : Phys) ρ ×ˢ ball (0 : Phys) ρ, ‖E.twoHoleChartColumn hN c R z‖ₑ ^ 2 < ∞ := by
  let S := Λ.supercell l hl
  let bc : Fin 3 → ℝ := fun k => toCoord S c k - 1 / 2
  let bR : Fin 3 → ℝ := fun k => toCoord S R k - 1 / 2
  let G : Phys × Phys → ℝ≥0∞ := fun w => ‖E.twoColumn hN (S.lift id w.1, S.lift id w.2)‖ₑ ^ 2
  have hmp := (SharedWard.project_chart_preserving S bc).prod (SharedWard.project_chart_preserving S bR)
  have hg : Measurable fun xy : Cell × Cell => ‖E.twoColumn hN xy‖ₑ ^ 2 :=
    (E.twoColumn_stronglyMeasurable hN).eNorm.pow_const 2
  have h0 : ∫⁻ w, G w ∂((volume.restrict (hardyChartRegion S bc)).prod
      (volume.restrict (hardyChartRegion S bR))) < ∞ := by
    have e : G = fun w => (fun xy : Cell × Cell => ‖E.twoColumn hN xy‖ₑ ^ 2)
        (Prod.map (S.lift id) (S.lift id) w) := rfl
    rw [e, hmp.lintegral_comp hg, E.lintegral_twoColumn hN]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (ENNReal.natCast_lt_top _)
  have h1 : ∫⁻ w in hardyChartRegion S bc ×ˢ hardyChartRegion S bR, G w < ∞ := by
    rwa [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hmeasB : MeasurableSet (ball (0 : Phys) ρ ×ˢ ball (0 : Phys) ρ) :=
    measurableSet_ball.prod measurableSet_ball
  have hmeasB' : MeasurableSet (ball c ρ ×ˢ ball R ρ) := measurableSet_ball.prod measurableSet_ball
  have hshift : ∀ z : Phys × Phys, (ball (0 : Phys) ρ ×ˢ ball (0 : Phys) ρ).indicator
      (fun z => ‖E.twoHoleChartColumn hN c R z‖ₑ ^ 2) z =
      (ball c ρ ×ˢ ball R ρ).indicator G ((c, R) + z) := by
    intro z
    have hmem : z ∈ ball (0 : Phys) ρ ×ˢ ball (0 : Phys) ρ ↔ (c, R) + z ∈ ball c ρ ×ˢ ball R ρ := by
      simp only [mem_prod, mem_ball, Prod.fst_add, Prod.snd_add, dist_eq_norm,
        add_sub_cancel_left, sub_zero]
    by_cases hz : z ∈ ball (0 : Phys) ρ ×ˢ ball (0 : Phys) ρ
    · rw [indicator_of_mem hz, indicator_of_mem (hmem.1 hz)]
      show ‖E.twoColumn hN (cellPoint S c + cellPoint S z.1, cellPoint S R + cellPoint S z.2)‖ₑ ^ 2 =
        ‖E.twoColumn hN (cellPoint S (c + z.1), cellPoint S (R + z.2))‖ₑ ^ 2
      rw [cellPoint_add_phys, cellPoint_add_phys]
    · rw [indicator_of_notMem hz, indicator_of_notMem (fun h => hz (hmem.2 h))]
  rw [← lintegral_indicator hmeasB]
  simp_rw [hshift]
  rw [Measure.volume_eq_prod, lintegral_add_left_eq_self (fun w => (ball c ρ ×ˢ ball R ρ).indicator G w),
    ← Measure.volume_eq_prod, lintegral_indicator hmeasB']
  refine lt_of_le_of_lt (lintegral_mono_set fun w hw => ?_) h1
  exact ⟨mem_chartRegion S hfit hw.1, mem_chartRegion S hfit hw.2⟩

/-- **Square integrability of the chart column on almost every small sphere.** -/
theorem ae_sphere_memLp_twoHoleChartColumn (hN : 2 ≤ M.q * l ^ 3) (c R : Phys) {ρ : ℝ}
    (hfit : ‖toCoordCLM (Λ.supercell l hl)‖ * ρ < 1 / 2) :
    ∀ᵐ y ∂(volume.restrict (ball (0 : Phys) ρ)), ∀ᵐ r ∂(volume.restrict (Ioo (0 : ℝ) ρ)),
      MemLp (fun ω : sphere (0 : Phys) 1 => E.twoHoleChartColumn hN c R (r • (ω : Phys), y)) 2
        sphMeasure := by
  let F := E.twoHoleChartColumn hN c R
  have hF : StronglyMeasurable F := E.twoHoleChartColumn_stronglyMeasurable hN c R
  let f : Phys × Phys → ℝ≥0∞ := fun z => ‖F z‖ₑ ^ 2
  have hf : Measurable f := hF.eNorm.pow_const 2
  have hL := E.lintegral_twoHoleChartColumn_lt_top hN c R hfit
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_symm _ hf.aemeasurable] at hL
  have hy := ae_lt_top' (hf.lintegral_prod_left' (μ := volume.restrict (ball (0 : Phys) ρ))).aemeasurable
    hL.ne
  filter_upwards [hy] with y hy
  let G : Phys → ℝ≥0∞ := (ball (0 : Phys) ρ).indicator fun x => f (x, y)
  have hG : Measurable G := (hf.comp (measurable_id.prodMk measurable_const)).indicator measurableSet_ball
  have hy' : ∫⁻ x, G x < ∞ := by rwa [lintegral_indicator measurableSet_ball]
  rw [lintegral_polar_radial hG] at hy'
  have hmeas : Measurable fun r : ℝ => ENNReal.ofReal (r ^ 2) *
      ∫⁻ ω, G (r • (ω : Phys)) ∂sphMeasure := by
    refine (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)).mul ?_
    exact (hG.comp (measurable_fst.smul (measurable_subtype_coe.comp measurable_snd))).lintegral_prod_right'
  have hr := ae_lt_top' hmeas.aemeasurable hy'.ne
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hr,
    ae_restrict_mem measurableSet_Ioo] with r hr hrI
  have hr2 : ENNReal.ofReal (r ^ 2) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact pow_pos hrI.1 2
  have hI : ∫⁻ ω, G (r • (ω : Phys)) ∂sphMeasure < ∞ := by
    by_contra h
    rw [not_lt, top_le_iff] at h
    rw [h, ENNReal.mul_top hr2] at hr
    exact lt_irrefl _ hr
  have hGe : ∀ ω : sphere (0 : Phys) 1, G (r • (ω : Phys)) = ‖F (r • (ω : Phys), y)‖ₑ ^ 2 := by
    intro ω
    have hn : r • (ω : Phys) ∈ ball (0 : Phys) ρ := by
      rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_of_nonneg hrI.1.le]
      exact hrI.2
    simp only [G, indicator_of_mem hn, f]
  simp_rw [hGe] at hI
  have hm : StronglyMeasurable fun ω : sphere (0 : Phys) 1 => F (r • (ω : Phys), y) :=
    hF.comp_measurable (g := fun ω : sphere (0 : Phys) 1 => (r • (ω : Phys), y))
      ((measurable_subtype_coe.const_smul r).prodMk measurable_const)
  exact (memLp_two_iff_lintegral hm.aestronglyMeasurable).2 hI

end GroundCell

end ThermalCrystals.Ground
