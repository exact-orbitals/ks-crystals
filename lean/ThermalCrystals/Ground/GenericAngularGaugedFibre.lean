import ThermalCrystals.Ground.GenericAngularGroundGaugeSlice
import ThermalCrystals.Ground.GenericAngularGroundGraphIntegrable

/-! # The physical y-gauged ground state in the supported exterior angular fibre -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal ContDiff
namespace ThermalCrystals.Ground
open ColumnEngine TransverseDomain PhysicalBoundary
open private chartWeak_map from ThermalCrystals.Ground.GenericProductChartMultiplier
open private tagCoords_symm_preserving ae_section_memLp from ThermalCrystals.Ground.GenericAngularGroundColumn
open private twoTagChartLift_memLp twoTag_cutoff_gradient from ThermalCrystals.Ground.GenericTwoTagChartColumn
open private sectorY cd from ThermalCrystals.Ground.GenericAngularGroundGaugeSlice
local notation "volY" => (volume : Measure Phys)
local notation "volP" => (volume : Measure (Phys × Phys))

private theorem gauge_joint_mem {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (ζ b : ℝ) {u : Phys × Phys → B} (mu : MemLp u 2 volP)
    (s : ∀ᵐ p ∂volP, b<‖p.2‖ → u p=0) : MemLp (fun p => cuspGauge ζ p.2 • u p) 2 volP := by
  let C := Real.exp (|ζ| * max 0 b)
  have cg : Continuous (fun p : Phys × Phys => cuspGauge ζ p.2) := Real.continuous_exp.comp (continuous_const.mul continuous_snd.norm)
  apply (mu.norm.const_mul C).mono' (cg.aestronglyMeasurable.smul mu.aestronglyMeasurable)
  filter_upwards [s] with p hp
  change ‖cuspGauge ζ p.2 • u p‖ ≤ C*‖u p‖
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (show 0 < cuspGauge ζ p.2 from Real.exp_pos _)]
  by_cases h : b<‖p.2‖
  · simp [hp h]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  gcongr
  · exact le_abs_self ζ
  · exact (not_lt.mp h).trans (le_max_right ..)

private def shiftY (R : Phys) (p : Phys × Phys) := (p.1,p.2+R)
private theorem shiftY_preserving (R : Phys) : MeasurePreserving (shiftY R) volP volP :=
  (MeasurePreserving.id volY).prod (measurePreserving_add_right volY R)

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1≤l} (Γ : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n" => M.q*l^3-2
local notation "K" => ColumnSpace' S n

private theorem slice_joint_mem (hn : 2≤M.q*l^3) (T : K →L[ℂ] K) (R : Phys) (b b' : Fin 3 → ℝ)
    {χ η : Phys → ℝ} (sx : Continuous χ) (sy : Continuous η) (cx : HasCompactSupport χ) (cy : HasCompactSupport η)
    (ix : tsupport χ ⊆ hardyChartRegion S b) (iy : tsupport η ⊆ hardyChartRegion S b') (f : ℕ → SpaceSpinL2 S (M.q*l^3)) :
    MemLp (fun p : Phys × Phys => Γ.chartYSlice hn T R χ η f p.1 p.2) 2 volP :=
  (T.comp_memLp' (twoTagChartLift_memLp S b b' sx sy cx cy ix iy (Γ.twoLevelColumn_memLp hn f))).comp_measurePreserving
    (shiftY_preserving R)

attribute [local irreducible] graph supported embed
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

/-- On the fixed physical transverse patch Γ's true y-exponential gauge belongs
to the actual angular Sobolev/form graph. Its transverse weak derivatives retain
both the original tag derivative and the exponential drift. -/
theorem twoColumn_yGauge_supported (hn : 2≤M.q*l^3) (c R : Cell) (o : Phys) {δ : ℝ} (hδ : 0<δ) (ζ : ℝ)
    {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    (E : Q →L[ℂ] K) (inj : Function.Injective E) (range : ∀ v, TwoHoleFormDomain c R δ v ↔ ∃ q, E q=v)
    (cut : FieldTagCutoffs S) {Y : Set Phys} (mY : MeasurableSet Y)
    (inside : ∀ y, y+o∈tsupport cut.η → y∈Y) :
    let T := twoHoleSmoothMask S n c R δ
    let f := Γ.chartYSlice hn T o cut.χ cut.η Γ.cell.ψ
    let d := Γ.chartYSliceD hn T o cut.χ cut.η Γ.cell.ψ
    ∃ w : GraphColumn E mY, ∀ᵐ x ∂volY,
      (lpValue (B:=K) (graphColumnValue E mY w x) =ᵐ[volY] fun y => cuspGauge ζ y • f x y) ∧
      ∀ i, lpValue (B:=K) (graphColumnDy E mY w i x) =ᵐ[volY] cuspGaugeD ζ (f x) (d x) i := by
  intro T f d
  let _ : TopologicalSpace.SeparableSpace Q := separable_of_embedding E inj
  obtain ⟨q,_,qe,_,_⟩ := Γ.twoColumn_localized_form_graph hn c R hδ E inj range cut.b cut.d cut.sx cut.sy cut.cx cut.cy cut.ix cut.iy
    (Y:=univ) (subset_univ _)
  let u := fun p => q (jointTagCoords.symm (shiftY o p))
  have tr := tagCoords_symm_preserving.comp (shiftY_preserving o)
  have mu : MemLp u 2 volP := (Lp.memLp q).comp_measurePreserving tr
  have rep : (fun p => E (u p)) =ᵐ[volP] fun p => f p.1 p.2 := by
    have h := tr.quasiMeasurePreserving.ae qe
    filter_upwards [h] with p hp
    simpa only [u,f,T,chartYSlice,Γ.twoColumn_eq_twoLevelColumn hn,Function.comp_def,jointTagCoords.apply_symm_apply,shiftY] using hp
  obtain ⟨B,hB⟩ := cut.cy.isBounded.subset_closedBall o
  have zero (p : Phys × Phys) (ht : p.2+o∉tsupport cut.η) : f p.1 p.2=0 := by
    simp [f,chartYSlice,twoTagChartLift,image_eq_zero_of_notMem_tsupport ht]
  have out (p : Phys × Phys) (h : B<‖p.2‖) : p.2+o∉tsupport cut.η := by
    intro s
    have a := mem_closedBall.mp (hB s)
    simp only [dist_eq_norm,add_sub_cancel_right,not_le.mpr h] at a
  have u0 : ∀ᵐ p ∂volP, p.2+o∉tsupport cut.η → u p=0 := rep.mono fun p hp h => inj ((hp.trans (zero p h)).trans (map_zero E).symm)
  let ug := fun p : Phys × Phys => cuspGauge ζ p.2 • u p
  have mUg := gauge_joint_mem ζ B mu (u0.mono fun p h hb => h (out p hb))
  have insideU : ∀ᵐ p ∂volP, p.2∉Y → ug p=0 := u0.mono fun p h e =>
    (congrArg (cuspGauge ζ p.2 • ·) (h fun ht => e (inside p.2 ht))).trans (smul_zero _)
  have ge : (fun p => E (ug p)) =ᵐ[volP] fun p => cuspGauge ζ p.2 • f p.1 p.2 :=
    rep.mono fun p e => (E.map_smul_of_tower _ _).trans (congrArg (cuspGauge ζ p.2 • ·) e)
  have er := Measure.ae_ae_of_ae_prod (μ:=volY) (ν:=volY)
    (p:=fun p => E (ug p)=cuspGauge ζ p.2 • f p.1 p.2) ge
  have mf := Γ.slice_joint_mem hn T o cut.b cut.d cut.sx.continuous cut.sy.continuous cut.cx cut.cy cut.ix cut.iy Γ.cell.ψ
  have mg := gauge_joint_mem ζ B mf (.of_forall fun p hb => zero p (out p hb))
  have md (i : Fin 3) : MemLp (fun p : Phys × Phys => cuspGaugeD ζ (f p.1) (d p.1) i p.2) 2 volP := by
    let a := twoTag_cutoff_gradient cut.sy cut.cy i
    have fd := (Γ.slice_joint_mem hn T o cut.b cut.d cut.sx.continuous a.1 cut.cx a.2.1 cut.ix (a.2.2.trans cut.iy) Γ.cell.ψ).add
      (Γ.slice_joint_mem hn T o cut.b cut.d cut.sx.continuous cut.sy.continuous cut.cx cut.cy cut.ix cut.iy (sectorY hn Γ.cell.ψ i))
    have Dg := gauge_joint_mem ζ B (u:=fun p => d p.1 i p.2) fd (.of_forall fun p hb => by
      have yy := out p hb
      have dy : p.2+o∉tsupport (cd cut.η i) := fun q => yy (a.2.2 q)
      simp [d,chartYSliceD,chartYSlice,twoTagChartLift,image_eq_zero_of_notMem_tsupport yy,
        image_eq_zero_of_notMem_tsupport dy])
    have mdir : MemLp (fun p : Phys × Phys => cuspDirection i p.2) ∞ volP := by
      have sm : Measurable (fun p : Phys × Phys => cuspDirection i p.2) :=
        ((EuclideanSpace.proj i : Phys →L[ℝ] ℝ).continuous.measurable.div continuous_norm.measurable).comp measurable_snd
      refine memLp_top_of_bound sm.aestronglyMeasurable 1 (.of_forall fun p => ?_)
      change ‖p.2 i / ‖p.2‖‖ ≤ 1
      rw [Real.norm_eq_abs,abs_div,abs_norm]
      by_cases h : p.2=0
      · simp [h]
      exact (div_le_one (norm_pos_iff.mpr h)).mpr (PiLp.norm_apply_le p.2 i)
    exact (((mdir.const_mul ζ).smul (r:=2) mg).add Dg)
  have hw := Γ.twoColumn_yGauge_H2 hn T o ζ cut.b cut.d cut.sx cut.sy cut.cx cut.cy cut.ix cut.iy
  have sw : ∀ᵐ x ∂volY, HasHilbertWeakGradient (fun y => E (ug (x,y))) (cuspGaugeD ζ (f x) (d x)) := by
    filter_upwards [hw,er] with x h e
    exact chartWeakGradient_congr_ae h.2.2.2.1 (Filter.EventuallyEq.symm e) (fun _ => .rfl)
  let C := exists_supported_chart_column E mY mUg md insideU sw
  refine ⟨C.choose,?_⟩
  filter_upwards [C.choose_spec,er] with x h e
  exact ⟨((embed_ae E mY (lpValue C.choose x).val.fst).trans (h.1.mono fun y hy => congrArg E hy)).trans e,h.2⟩

/-- The primary weak gradient of the y-gauged physical column in the full
transverse kinetic fibre. Each component is the actual primary tag derivative
plus the primary cutoff derivative, multiplied by the transverse gauge. -/
theorem twoColumn_yGauge_first_gradient (hn : 2≤M.q*l^3) (o : Phys) (ζ : ℝ)
    (cut : FieldTagCutoffs S) (T : K →L[ℂ] K) (U : Lp (Lp K 2 volY) 2 volY)
    (rep : ∀ᵐ x ∂volY, lpValue (B:=K) (lpValue (B:=Lp K 2 volY) U x) =ᵐ[volY]
      fun y => cuspGauge ζ y • Γ.chartYSlice hn T o cut.χ cut.η Γ.cell.ψ x y) :
    let dx := fun j p => twoTagChartLift S (fun x => gradient cut.χ x j) cut.η (Γ.twoColumn hn) p +
      twoTagChartLift S cut.χ cut.η (Γ.twoColumnGradFirst hn j) p
    ∃ D : Fin 3 → Lp (Lp K 2 volY) 2 volY,
      HasHilbertWeakGradient (lpValue (B:=Lp K 2 volY) U) (fun i => lpValue (B:=Lp K 2 volY) (D i)) ∧
      ∀ i, ∀ᵐ x ∂volY, lpValue (B:=K) (lpValue (B:=Lp K 2 volY) (D i) x) =ᵐ[volY]
        fun y => cuspGauge ζ y • T (dx i (x,y+o)) := by
  intro dx
  let f := twoTagChartLift S cut.χ cut.η (Γ.twoColumn hn)
  have a := Γ.twoColumn_jointChart_H1 hn cut.b cut.d cut.sx cut.sy cut.cx cut.cy cut.ix cut.iy
  have mf : MemLp f 2 volP := by
    simpa only [f,Function.comp_def,jointTagCoords.apply_symm_apply] using
      a.1.comp_measurePreserving tagCoords_symm_preserving
  have md (i : Fin 3) : MemLp (dx i) 2 volP := by
    simpa only [dx,Function.comp_def,jointTagCoords.apply_symm_apply,Fin.addCases_left] using
      (a.2.1 (Fin.castAdd 3 i)).comp_measurePreserving tagCoords_symm_preserving
  obtain ⟨B,hB⟩ := cut.cy.isBounded.subset_closedBall o
  have out (p : Phys × Phys) (h : B<‖p.2‖) : p.2+o∉tsupport cut.η := by
    intro s
    have a := mem_closedBall.mp (hB s)
    simp only [dist_eq_norm,add_sub_cancel_right,not_le.mpr h] at a
  have mg := gauge_joint_mem ζ B ((T.comp_memLp' mf).comp_measurePreserving (shiftY_preserving o))
    (.of_forall fun p h => by simp [f,shiftY,twoTagChartLift,image_eq_zero_of_notMem_tsupport (out p h)])
  have mD (i : Fin 3) := gauge_joint_mem ζ B ((T.comp_memLp' (md i)).comp_measurePreserving (shiftY_preserving o))
    (.of_forall fun p h => by simp [dx,shiftY,twoTagChartLift,image_eq_zero_of_notMem_tsupport (out p h)])
  choose D hd using fun i => exists_curry_physical_L2 (mD i)
  have slice := Γ.twoColumn_productChart_weakGradient_first hn cut.b cut.d cut.χ cut.η cut.sx cut.cx cut.ix cut.iy
  have swap : MeasurePreserving Prod.swap volP volP := Measure.measurePreserving_swap
  have sw : ∀ᵐ y ∂volY, HasHilbertWeakGradient (fun x => T (f (x,y))) (fun i x => T (dx i (x,y))) := by
    filter_upwards [slice,ae_section_memLp (mf.comp_measurePreserving swap),
      ae_all_iff.mpr (fun i => ae_section_memLp ((md i).comp_measurePreserving swap))] with y weak m m'
    exact chartWeak_map T m m' weak
  refine ⟨D,weak_first_of_sections mg mD (Lp.memLp U) (fun i => Lp.memLp (D i)) rep hd ?_,hd⟩
  filter_upwards [(measurePreserving_add_right volY o).quasiMeasurePreserving.ae sw] with y h
  exact HasHilbertWeakGradient.real_smul h (cuspGauge ζ y)

end GroundCell
end ThermalCrystals.Ground
