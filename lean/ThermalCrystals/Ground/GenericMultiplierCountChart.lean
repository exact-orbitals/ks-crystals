import ThermalCrystals.Ground.GenericTwoTagExteriorFieldBudget
import ThermalCrystals.Ground.TwoHoleCountMoments
import ThermalCrystals.Ground.GenericMultiplierPhysicalSymbols
import ThermalCrystals.Ground.ColdCountPhysicalMoment

/-! # The count moments on the actual masked configuration measure -/

noncomputable section
open MeasureTheory Metric Set
open scoped ENNReal ContDiff NNReal
namespace ThermalCrystals.Ground
open SharedWard PhysicalBoundary ColumnEngine SpectatorSymbol
open private twoTagChartLift_memLp from ThermalCrystals.Ground.GenericTwoTagChartColumn
namespace GroundCell
section Chart
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "n" => N-2
local notation "X" => ProductChartSpace 6
local notation "P" => ColumnIndex' n
local notation "K" => ColumnSpace' S n
local notation "tags" => (volume : Measure (Phys × Phys))

/-- Contraction by either compact tag cutoff costs at most the original two-tag
mass on the projected physical balls. The two charts may meet any periodic seam. -/
theorem fieldChartValue_le_radial (Γ : GroundCell M l hl) (hn : 2 ≤ N) (cut : FieldTagCutoffs S)
    (c R : Phys) (r₁ r₂ : ℝ) (supp : tsupport cut.χ ⊆ closedBall c r₁ ∧ tsupport cut.η ⊆ closedBall R r₂)
    (unit : ∀ z, cut.χ z ∈ Icc 0 1 ∧ cut.η z ∈ Icc 0 1) (J : K →L[ℂ] K) :
    ENNReal.ofReal (‖Γ.fieldChartValue hn cut J Γ.cell.ψ‖^2) ≤
    ∫⁻ u in radialCoreBall S c r₁ ×ˢ radialCoreBall S R r₂, ‖J (Γ.twoColumn hn u)‖ₑ^2
      ∂((cellMeasure S).prod (cellMeasure S)) := by
  let F := twoTagChartLift S cut.χ cut.η (Γ.twoColumn hn)
  let f (u : Cell × Cell) := ‖J (Γ.twoColumn hn u)‖ₑ^2
  let A := radialCoreBall S c r₁ ×ˢ radialCoreBall S R r₂
  let D := hardyChartRegion S cut.b ×ˢ hardyChartRegion S cut.d
  let project (z : Phys × Phys) := (greenProjection S z.1,greenProjection S z.2)
  have ma : MeasurableSet A := (measurableSet_radialCoreBall ..).prod (measurableSet_radialCoreBall ..)
  have md (x : Fin 3 → ℝ) : MeasurableSet (hardyChartRegion S x) :=
    (coordMeasurableEquiv S).measurableEmbedding.measurableSet_image.mpr
      (MeasurableSet.univ_pi' fun _ => measurableSet_Ioc)
  have mf : Measurable f :=
    (J.continuous.comp_stronglyMeasurable (Γ.twoColumn_stronglyMeasurable hn)).eNorm.pow_const _
  have mF := J.comp_memLp' (twoTagChartLift_memLp S cut.b cut.d cut.sx.continuous cut.sy.continuous
    cut.cx cut.cy cut.ix cut.iy (Γ.twoColumn_memLp hn))
  rw [Γ.fieldChart_mass_eq, ofReal_integral_eq_lintegral_ofReal (f:=fun z => ‖J (twoTagChartLift S cut.χ cut.η (Γ.twoColumn hn) z)‖^2)
    ((memLp_two_iff_integrable_sq_norm mF.aestronglyMeasurable).mp mF)
    (.of_forall fun _ => sq_nonneg _)]
  calc
    _ ≤ ∫⁻ z, D.indicator (fun v => A.indicator f (project v)) z ∂tags := by
      apply lintegral_mono
      intro z
      by_cases hχ : cut.χ z.1 = 0
      · simp [twoTagChartLift,hχ]
      by_cases hη : cut.η z.2 = 0
      · simp [twoTagChartLift,hη]
      have sx := subset_tsupport cut.χ hχ
      have sy := subset_tsupport cut.η hη
      have da : z ∈ D := ⟨cut.ix sx,cut.iy sy⟩
      have aa : project z ∈ A := ⟨⟨z.1,supp.1 sx,rfl⟩,⟨z.2,supp.2 sy,rfl⟩⟩
      rw [indicator_of_mem da,indicator_of_mem aa]
      let u := Γ.twoColumn hn (project z)
      let a := cut.χ z.1*cut.η z.2
      have ha : a ∈ Icc 0 1 :=
        ⟨mul_nonneg (unit _).1.1 (unit _).2.1,
          (mul_le_mul (unit _).1.2 (unit _).2.2 (unit _).2.1 zero_le_one).trans (one_mul 1).le⟩
      change ENNReal.ofReal (‖J (a • u)‖^2) ≤ ‖J u‖ₑ^2
      rw [←ofReal_norm, ←ENNReal.ofReal_pow (norm_nonneg _), J.map_smul_of_tower, norm_smul,
        Real.norm_of_nonneg ha.1]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (mul_nonneg ha.1 (norm_nonneg _))
        (mul_le_of_le_one_left (norm_nonneg _) ha.2) 2)
    _ = _ := by
      rw [lintegral_indicator ((md cut.b).prod (md cut.d)),←lintegral_indicator ma]
      have projectMP := (project_chart_preserving S cut.b).prod (project_chart_preserving S cut.d)
      rw [Measure.prod_restrict] at projectMP
      exact projectMP.lintegral_comp (mf.indicator ma)

end Chart

/-- Uniform all-order count control for the true signed-field bootstrap measure.
The physical count estimate supplies its constant before the ground ensemble,
cell size, centres, exterior radius and tag cutoffs. -/
theorem twoColumnFieldMeasure_count {Λ : Lattice} (M : NeutralMotif Λ) (r₁ r₂ : ℝ) (b : ℕ) :
    ∃ C : ℝ≥0, ∀ {l : ℕ} {hl : 1 ≤ l} (Γ : GroundCell M l hl) (hn : 2 ≤ M.q*l^3)
      (cut : FieldTagCutoffs (Λ.supercell l hl)) (c R : Phys) (δ : ℝ),
      tsupport cut.χ ⊆ closedBall c r₁ → tsupport cut.η ⊆ closedBall R r₂ →
      (∀ z, cut.χ z ∈ Icc 0 1 ∧ cut.η z ∈ Icc 0 1) →
      let S := Λ.supercell l hl
      let x := greenProjection S c
      let y := greenProjection S R
      ∫⁻ w : ProductChartSpace 6 × ColumnIndex' (M.q*l^3-2),
        ENNReal.ofReal (twoHoleCountMajorant l x y (fun i => (w.2.2.2.2 i).1))^b
        ∂Γ.twoColumnFieldMeasure hn cut x y δ ≤ C := by
  obtain ⟨C,cent⟩ := GroundCell.twoHoleCountMajorant_moment (groundCountExpMoment_physical M) r₁ r₂ b
  refine ⟨C.toNNReal,?_⟩
  intro l hl Γ hn cut c R δ hx hy unit S x y
  let n := M.q*l^3-2
  let s := rep S _ (countSmooth S l x y n)
  let g := twoHoleSmoothRep n x y δ
  let F := Γ.twoColumnChartEntry hn
  let m := jointTagCutoff cut.χ cut.η
  let ν := ((volume : Measure (ProductChartSpace 6)).prod (columnMeasure' S n))
  have hm : Measurable m := ((cut.sx.continuous.comp (continuous_fst.comp jointTagCoords.continuous)).mul
    (cut.sy.continuous.comp (continuous_snd.comp jointTagCoords.continuous))).measurable
  have pM : Measurable (fun w : ProductChartSpace 6 × ColumnIndex' n => w.2.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have sm := s.continuous.measurable.comp pM
  have md := (((hm.comp measurable_fst).mul (g.continuous.measurable.comp pM)).pow_const 2).mul
    ((Γ.measurable_twoColumnChartEntry hn).norm.pow_const 2)
  change (∫⁻ w, ENNReal.ofReal (s w.2.2.2.2)^b ∂Γ.twoColumnFieldMeasure hn cut x y δ) ≤ _
  unfold twoColumnFieldMeasure maskedColumnMeasure
  have hweight : AEMeasurable (fun w : ProductChartSpace 6 × ColumnIndex' n =>
    ENNReal.ofReal ((m w.1*g w.2.2.2.2)^2*‖F w‖^2)) ν := md.ennreal_ofReal.aemeasurable
  have hpow : AEMeasurable (fun w : ProductChartSpace 6 × ColumnIndex' n =>
    ENNReal.ofReal (s w.2.2.2.2)^b) ν := (sm.ennreal_ofReal.pow_const b).aemeasurable
  change (∫⁻ w, ENNReal.ofReal (s w.2.2.2.2)^b ∂ν.withDensity
    (fun w => ENNReal.ofReal ((m w.1*g w.2.2.2.2)^2*‖F w‖^2))) ≤ _
  rw [lintegral_withDensity_eq_lintegral_mul₀ hweight hpow]
  have mcost := Γ.twoColumn_chart_mass_trace hn cut (s^b)
  calc
    _ ≤ ∫⁻ w, ENNReal.ofReal ((m w.1*(s^b) w.2.2.2.2)^2*‖F w‖^2) ∂ν := by
      apply lintegral_mono
      intro w
      let p := w.2
      have hs : 1 ≤ s p.2.2.2 := one_le_twoHoleCountMajorant ..
      have sg : (g p.2.2.2)^2 ≤ 1 := (pow_le_pow_left₀ (twoHoleSmooth_nonneg x y δ n p)
        (twoHoleSmooth_le_one x y δ n p) 2).trans_eq (one_pow 2)
      have sb := one_le_pow₀ hs (n:=b)
      change ENNReal.ofReal ((m w.1*g p.2.2.2)^2*‖F w‖^2)*ENNReal.ofReal (s p.2.2.2)^b ≤ _
      rw [←ENNReal.ofReal_pow (zero_le_one.trans hs),←ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      apply ENNReal.ofReal_le_ofReal
      change _ ≤ (m w.1*(s p.2.2.2)^b)^2*‖F w‖^2
      have coeff := (mul_le_mul_of_nonneg_right sg (zero_le_one.trans sb)).trans
        ((one_mul _).le.trans (le_self_pow₀ sb (by decide : 2 ≠ 0)))
      calc
        _ = ((m w.1)^2*‖F w‖^2)*((g p.2.2.2)^2*(s p.2.2.2)^b) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left coeff (mul_nonneg (sq_nonneg (m w.1)) (sq_nonneg ‖F w‖))
        _ = _ := by ring
    _ = _ := mcost.symm
    _ ≤ _ := Γ.fieldChartValue_le_radial hn cut c R r₁ r₂ ⟨hx,hy⟩ unit _
    _ ≤ _ := cent Γ hn c R c R (measurableSet_radialCoreBall ..) (measurableSet_radialCoreBall ..) Subset.rfl Subset.rfl

end GroundCell
end ThermalCrystals.Ground
