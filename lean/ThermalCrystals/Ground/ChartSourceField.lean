module

public import ThermalCrystals.Ground.TransportedField
public import ThermalCrystals.Ground.LocalKineticEnergy
public import ThermalCrystals.Ground.LocalPairEnergy
public import ThermalCrystals.GreenFunctionSplit
public import ThermalCrystals.TaggedHessianShortAnchorCost
public import ThermalCrystals.CellCoordinates
public import ThermalCrystals.CellMeasure
public import ThermalCrystals.EuclideanCalculus

/-! # The field of one charge in a chart

A chart ball lies inside one period, so the smeared field energy of a single charge in it is at
most its energy on the whole torus. -/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff InnerProductSpace BigOperators ComplexConjugate

namespace ThermalCrystals.Ground.FieldWeightedJets

open Interacting SmoothMultiplier Transport LocalEnergy TaggedHessian RadialCountCutoff

/-- If the chart of radius `8 b` fits into the period, then so does a ball of radius `16 b` with
room to spare. -/
theorem greenInjectivityRadius_gt_of_chartFits {S : Lattice} {b : ℝ}
    (hfit : ChartFits S (8 * b)) :
    16 * b < greenInjectivityRadius S := by
  obtain ⟨_, ⟨m, hm, heq⟩, _⟩ := greenInjectivityRadius_spec S
  have hgap := chartFits_gap S (8 * b) hfit m hm
  change 4 * (8 * b) < ‖greenLatticeVector S m‖ at hgap
  linarith

theorem windowFit_four_mul_of_chartFits {S : Lattice} {b : ℝ}
    (hfit : ChartFits S (8 * b)) :
    WindowFit S (4 * b) where
  fit := by
    have h := greenInjectivityRadius_gt_of_chartFits hfit
    linarith
  coord v hv d :=
    chartFits_abs_lt_half hfit (hv.trans (by linarith [norm_nonneg v])) d

theorem windowFit_of_le_four_mul {S : Lattice} {b a : ℝ}
    (hfit : ChartFits S (8 * b)) (ha : a ≤ 4 * b) :
    WindowFit S a where
  fit := by
    have h16 := greenInjectivityRadius_gt_of_chartFits hfit
    linarith
  coord v hv d :=
    (windowFit_four_mul_of_chartFits hfit).coord v (hv.trans (by linarith)) d

private theorem smearedCharge_singleton (S : Lattice) (η : NeutralSmear)
    (q : ℝ) (z₀ θ : Cell) :
    smearedCharge S η [(q, z₀)] θ = q * periodizedSmear S η.profile (θ - z₀) := by
  simp [smearedCharge]

/-- The smeared potential of one charge is a translate of that of the unit charge at the origin. -/
theorem smearedPotential_singleton (S : Lattice) (G : Cell → ℝ) (η : NeutralSmear)
    (q : ℝ) (z₀ θ : Cell) :
    smearedPotential S G η [(q, z₀)] θ =
      q * smearedPotential S G η [(1, (0 : Cell))] (θ - z₀) := by
  unfold smearedPotential
  simp only [smearedCharge_singleton, sub_zero, one_mul]
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  have hsub : θ - y - z₀ = θ - z₀ - y := by abel
  rw [hsub]
  ring

/-- The energy of the field of one smeared charge on the whole torus. -/
theorem single_source_torus_fieldEnergy_eq (S : Lattice) {G : Cell → ℝ}
    (hG : IsPeriodicGreen S G) (η : NeutralSmear) (q : ℝ) (z₀ : Cell) :
    (∫ θ, ‖neutralField S G η [(q, z₀)] θ‖ ^ 2 ∂cellMeasure S) =
      4 * Real.pi * q ^ 2 * symmetricSmearPair S G η 0 := by
  rw [dirichletFieldEnergy_list S hG η [(q, z₀)]]
  have hpoint (θ : Cell) :
      smearedCharge S η [(q, z₀)] θ * smearedPotential S G η [(q, z₀)] θ =
        q ^ 2 * (periodizedSmear S η.profile ((θ - z₀) - toCell (toCoord S (0 : Phys))) *
          smearedPotential S G η [(1, (0 : Cell))] (θ - z₀)) := by
    have hz0 : toCell (toCoord S (0 : Phys)) = 0 := by
      change toCell (S.A⁻¹.mulVec (0 : Fin 3 → ℝ)) = 0
      rw [Matrix.mulVec_zero]
      rfl
    rw [smearedCharge_singleton, smearedPotential_singleton, hz0, sub_zero]
    ring
  simp_rw [hpoint]
  rw [integral_const_mul]
  have hshift :
      (∫ θ, periodizedSmear S η.profile ((θ - z₀) - toCell (toCoord S (0 : Phys))) *
          smearedPotential S G η [(1, (0 : Cell))] (θ - z₀) ∂cellMeasure S) =
        selfInteraction S G η 0 := by
    unfold selfInteraction
    rw [integral_cellMeasure_eq_mul, integral_cellMeasure_eq_mul]
    refine congrArg (S.vol * ·) ?_
    exact integral_sub_right_eq_self
      (fun θ : Cell => periodizedSmear S η.profile (θ - toCell (toCoord S (0 : Phys))) *
        smearedPotential S G η [(1, (0 : Cell))] θ) z₀
  have hself0 : symmetricSmearPair S G η 0 = selfInteraction S G η 0 := by
    have h0 : toCell (toCoord S (0 : Phys)) = 0 := by
      change toCell (S.A⁻¹.mulVec (0 : Fin 3 → ℝ)) = 0
      rw [Matrix.mulVec_zero]
      rfl
    simpa [h0] using symmetricSmearPair_at S hG η 0
  rw [hshift, ← hself0]
  ring

/-- If the chart of radius `8 b` fits into the period, then the field energy of a list of smeared
charges in a ball of radius at most `16 b` is at most its field energy on the torus. -/
theorem fieldEnergy_closedBall_le_torus_of_chartFits {S : Lattice} {b R : ℝ}
    (hfit : ChartFits S (8 * b)) (hR : R ≤ 16 * b)
    {G : Cell → ℝ} (hG : IsPeriodicGreen S G) (η : NeutralSmear)
    (X : List (ℝ × Cell)) (p : Fin 3 → ℝ) (v₀ : Phys) :
    CubePartition.fieldEnergy (closedBall v₀ R) (smearChart S G η X p) ≤
      ∫ θ, ‖neutralField S G η X θ‖ ^ 2 ∂cellMeasure S := by
  rcases lt_or_ge R 0 with hRneg | hR0
  · have hemp : closedBall v₀ R = ∅ := closedBall_eq_empty.mpr hRneg
    rw [CubePartition.fieldEnergy, hemp, Measure.restrict_empty, integral_zero_measure]
    exact integral_nonneg fun _ => sq_nonneg _
  let c₀ : Phys := fromCoord S p + v₀
  let F : Cell → ℝ := fun θ => ‖neutralField S G η X θ‖ ^ 2
  have hF_cont : Continuous F := ((neutralField_continuous S hG η X).norm).pow 2
  have hcell_cont : Continuous (fun x : Phys => F (reducePosition S x)) :=
    hF_cont.comp (continuous_reducePosition S)
  have hchart_eq (v : Phys) :
      ‖gradient (smearChart S G η X p) v‖ ^ 2 = F (reducePosition S (fromCoord S p + v)) := by
    have hgrad := smeared_chart_gradient S hG η X p v
    unfold smearChart
    rw [hgrad, norm_neg]
    have hcell : toCell (p + toCoord S v) = reducePosition S (fromCoord S p + v) := by
      unfold reducePosition
      have hlin : toCoord S (fromCoord S p + v) = toCoord S (fromCoord S p) + toCoord S v := by
        unfold toCoord
        rw [WithLp.ofLp_add, Matrix.mulVec_add]
      rw [hlin, toCoord_fromCoord]
    rw [hcell]
  have hshift_int :
      CubePartition.fieldEnergy (closedBall v₀ R) (smearChart S G η X p) =
        ∫ x in closedBall c₀ R, F (reducePosition S x) := by
    unfold CubePartition.fieldEnergy
    simp_rw [hchart_eq]
    have hmp : MeasurePreserving (fun v : Phys => fromCoord S p + v) volume volume :=
      measurePreserving_add_left volume (fromCoord S p)
    have hemb : MeasurableEmbedding (fun v : Phys => fromCoord S p + v) :=
      (Homeomorph.addLeft (fromCoord S p)).measurableEmbedding
    have himg : (fun v : Phys => fromCoord S p + v) '' closedBall v₀ R = closedBall c₀ R := by
      ext x
      simp only [mem_image, mem_closedBall, dist_eq_norm, c₀]
      constructor
      · rintro ⟨v, hv, rfl⟩
        have hsub : fromCoord S p + v - (fromCoord S p + v₀) = v - v₀ := by abel
        rwa [hsub]
      · intro hx
        refine ⟨x - fromCoord S p, ?_, by abel⟩
        have hsub : x - fromCoord S p - v₀ = x - (fromCoord S p + v₀) := by abel
        rwa [hsub]
    rw [← himg]
    exact (hmp.setIntegral_image_emb hemb (fun x => F (reducePosition S x)) (closedBall v₀ R)).symm
  rw [hshift_int]
  have hR' : R ≤ 2 * (8 * b) := by linarith
  have hsub_reg : closedBall c₀ R ⊆ hardyChartRegion S (centredChart S c₀) :=
    (closedBall_subset_closedBall hR').trans (closedBall_subset_chartRegion hfit c₀)
  have hreg_int :
      (∫ θ, F θ ∂cellMeasure S) =
        ∫ x in hardyChartRegion S (centredChart S c₀), F (reducePosition S x) := by
    have hcomp := integral_comp_chartPoint S c₀ hcell_cont
    simpa only [reducePosition_chartPoint] using hcomp
  rw [hreg_int]
  exact setIntegral_mono_set (integrableOn_chartRegion S (centredChart S c₀) hcell_cont)
    (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ hsub_reg)

/-- The field energy of one smeared charge in a ball of radius at most `16 b`. -/
theorem single_source_fieldEnergy_le_of_chartFits {S : Lattice} {b R : ℝ}
    (hfit : ChartFits S (8 * b)) (hR : R ≤ 16 * b)
    {G : Cell → ℝ} (hG : IsPeriodicGreen S G) (η : NeutralSmear)
    (q : ℝ) (z₀ : Cell) (p : Fin 3 → ℝ) (v₀ : Phys) :
    CubePartition.fieldEnergy (closedBall v₀ R) (smearChart S G η [(q, z₀)] p) ≤
      4 * Real.pi * q ^ 2 * symmetricSmearPair S G η 0 :=
  (fieldEnergy_closedBall_le_torus_of_chartFits hfit hR hG η [(q, z₀)] p v₀).trans_eq
    (single_source_torus_fieldEnergy_eq S hG η q z₀)

/-- The short-range part of the smeared Coulomb kernel is even. -/
private theorem shortKernel_neg (η : NeutralSmear) (v : Phys) :
    shortKernel η.profile (-v) = shortKernel η.profile v := by
  have hmp_neg : MeasurePreserving (MeasurableEquiv.neg Phys) (volume : Measure Phys) volume :=
    Measure.measurePreserving_neg (volume : Measure Phys)
  have hd_neg (u : Phys) : greenDoubleSmear η.profile (-u) = greenDoubleSmear η.profile u := by
    change (∫ y, η.profile y * η.profile (-u - y)) = ∫ y, η.profile y * η.profile (u - y)
    rw [← hmp_neg.integral_comp' (fun y : Phys => η.profile y * η.profile (-u - y))]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    change η.profile (-y) * η.profile (-u - -y) = η.profile y * η.profile (u - y)
    have h1 : η.profile (-y) = η.profile y := η.radial (-y) y (norm_neg y)
    have h2 : η.profile (-u - -y) = η.profile (u - y) := by
      have he : -u - -y = -(u - y) := by abel
      rw [he]
      exact η.radial (-(u - y)) (u - y) (norm_neg (u - y))
    rw [h1, h2]
  change greenBareCoulomb (-v) - (∫ y, greenBareCoulomb y * greenDoubleSmear η.profile (-v - y)) =
    greenBareCoulomb v - ∫ y, greenBareCoulomb y * greenDoubleSmear η.profile (v - y)
  have hb : greenBareCoulomb (-v) = greenBareCoulomb v := by
    simp [greenBareCoulomb, norm_neg]
  rw [hb]
  congr 1
  rw [← hmp_neg.integral_comp'
    (fun y : Phys => greenBareCoulomb y * greenDoubleSmear η.profile (-v - y))]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change greenBareCoulomb (-y) * greenDoubleSmear η.profile (-v - -y) =
    greenBareCoulomb y * greenDoubleSmear η.profile (v - y)
  have hb_y : greenBareCoulomb (-y) = greenBareCoulomb y := by
    simp [greenBareCoulomb, norm_neg]
  have he : -v - -y = -(v - y) := by abel
  rw [hb_y, he, hd_neg]

/-- The periodic short-range kernel is even. -/
theorem positiveShort_neg (S : Lattice) (η : NeutralSmear) (θ : Cell) :
    positiveShort S η (-θ) = positiveShort S η θ := by
  obtain ⟨x, rfl⟩ := toCell_surjective θ
  have hneg_cell : -toCell x = toCell (-x) := by
    funext i
    simp [toCell]
  unfold positiveShort
  simp only [hneg_cell, greenPeriodize_eq_periodizedSmear, periodizedSmear_toCell]
  refine congrArg (fun t : ℝ => max t 0) ?_
  rw [← (Equiv.neg (Fin 3 → ℤ)).tsum_eq]
  refine tsum_congr fun m => ?_
  have hcoord : (-x + fun i => ((-m) i : ℝ)) = -(x + fun i => (m i : ℝ)) := by
    funext i
    simp
    ring
  have hfrom : fromCoord S (-(x + fun i => (m i : ℝ))) =
      -fromCoord S (x + fun i => (m i : ℝ)) := by
    change WithLp.toLp 2 (S.A.mulVec (-(x + fun i => (m i : ℝ)))) = _
    rw [Matrix.mulVec_neg]
    rfl
  change shortKernel η.profile (fromCoord S (-x + fun i => ((-m) i : ℝ))) =
    shortKernel η.profile (fromCoord S (x + fun i => (m i : ℝ)))
  rw [hcoord, hfrom, shortKernel_neg]

end ThermalCrystals.Ground.FieldWeightedJets
