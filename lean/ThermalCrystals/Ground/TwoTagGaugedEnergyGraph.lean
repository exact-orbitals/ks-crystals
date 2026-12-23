module

public import ThermalCrystals.Ground.TwoTagLocalizedYGauge

/-! The two-tag cusp-gauged column and its six Cartesian weak derivative rows belong to a common
exterior energy graph. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff Topology
namespace ThermalCrystals.Ground.GroundCell
open ColumnRegularity LiftRegularity Interacting Transport

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "ns" => M.q*l^3-2
local notation "K" => ColumnSpace' S ns
local notation "P" => Phys × Phys
local notation "C6" => Euclid 6
local notation "μ6" => (volume : Measure C6)
local notation "μP" => (volume : Measure P)

variable (Γ : GroundCell M l hl) {c R : Phys} {δ C : ℝ} {last : ℕ}
variable {hN : M.q*l^3 = (M.q*l^3-2)+2}
variable {green : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
variable (Q₀ : Γ.NormingExteriorForm (n := M.q*l^3-2) hN green
  (reducePosition (Λ.supercell l hl) c) (reducePosition (Λ.supercell l hl) R)
  (((8 * δ) / (2 : ℝ)^last) / (l : ℝ)) C)

local instance stateGraphReal : InnerProductSpace ℝ Q₀.Carrier := by
  letI : NormedAddCommGroup Q₀.Carrier := Q₀.normed
  letI : InnerProductSpace ℂ Q₀.Carrier := Q₀.hilbert
  exact InnerProductSpace.rclikeToReal ℂ Q₀.Carrier
local instance stateKineticReal : InnerProductSpace ℝ K :=
  InnerProductSpace.rclikeToReal ℂ K

/-- The gauged column and its Cartesian kinetic rows. -/
private structure GaugeRows (H : Type*) where
  val : P → H
  dx : Fin 3 → P → H
  dy : Fin 3 → P → H

/-- Almost-everywhere identities and weak gradient laws for the gauged rows. -/
private structure GaugeLaws {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : GaugeRows H) : Prop where
  value_mem : MemLp A.val 2 μP
  dx_mem : ∀ i, MemLp (A.dx i) 2 μP
  dy_mem : ∀ i, MemLp (A.dy i) 2 μP
  x_weak : ∀ᵐ y ∂(volume : Measure Phys),
    HasHilbertWeakGradient (fun x => A.val (x,y)) (fun j x => A.dx j (x,y))
  y_weak : ∀ᵐ x ∂(volume : Measure Phys),
    HasHilbertWeakGradient (fun y => A.val (x,y)) (fun j y => A.dy j (x,y))

/-- The localized two-tag chart in the second-tag cusp gauge. -/
private def gaugeChart (hn : 2 ≤ N) (c R : Phys) (ζ : ℝ) (cut : FieldTagCutoffs S)
    (T : K →L[ℂ] K) : GaugeRows K :=
  let f := Γ.chartYSlice hn T R cut.χ cut.η Γ.cell.ψ
  let d := Γ.chartYSliceD hn T R cut.χ cut.η Γ.cell.ψ
  { val := fun z => cuspGauge ζ z.2 • f (z.1+c) z.2
    dx := fun j z => cuspGauge ζ z.2 • Γ.chartXSliceD hn T c R cut.χ cut.η Γ.cell.ψ z.2 j z.1
    dy := fun j z => cuspGaugeD ζ (f (z.1+c)) (d (z.1+c)) j z.2 }

set_option maxHeartbeats 2000000 in
private theorem gaugeChart_laws (hn : 2 ≤ N) (c R : Phys)
    (ζ : ℝ) (cut : FieldTagCutoffs S) (T : K →L[ℂ] K) :
    GaugeLaws (gaugeChart Γ hn c R ζ cut T) := by
  let A : GaugeRows K := gaugeChart Γ hn c R ζ cut T
  change GaugeLaws A
  have rows : MemLp A.val 2 μP ∧ (∀ j : Fin 3, MemLp (A.dx j) 2 μP) ∧
      (∀ j : Fin 3, MemLp (A.dy j) 2 μP) := Γ.twoColumn_yGauge_joint_H1_norms hn T c R ζ cut
  refine ⟨rows.1, rows.2.1, rows.2.2, ?_, ?_⟩
  · have hx := primary_family_weak Γ hn T c R cut.χ cut.η Γ.cell.ψ
      (fun k => (Γ.cell.graph k).memH1) cut.b cut.d cut.sx cut.sy.continuous
      cut.cx cut.cy cut.ix cut.iy
    filter_upwards [hx] with y hy
    exact HasHilbertWeakGradient.real_smul hy.2.2 (cuspGauge ζ y)
  · have hy := Γ.twoColumn_yGauge_H2 hn T R ζ cut.b cut.d cut.sx cut.sy cut.cx cut.cy cut.ix cut.iy
    let tr := measurePreserving_add_right (volume : Measure Phys) c
    filter_upwards [tr.quasiMeasurePreserving.ae hy] with x hx
    exact hx.2.2.2.1

set_option maxHeartbeats 1500000 in
private theorem gaugeChart_form (hn : 2 ≤ N) (hδ : 0 < δ) (ζ : ℝ)
    (cut : FieldTagCutoffs S)
    (mf : MemLp (gaugeChart Γ hn c R ζ cut (Γ.twoHoleDepthSmoothMask c R δ last)).val 2 μP) :
    ∃ q : P → Q₀.Carrier, MemLp q 2 μP ∧ (fun z => Q₀.evaluation (q z)) =ᵐ[μP]
      (gaugeChart Γ hn c R ζ cut (Γ.twoHoleDepthSmoothMask c R δ last)).val :=
  yGaugeRow_form (c := c) (R := R) (δ := δ) (last := last) Γ Q₀ hn hδ ζ cut mf

section FlatState
attribute [local instance] InnerProductSpace.complexToReal

set_option maxHeartbeats 1800000 in
private theorem flatStateRows {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (I : F →L[ℝ] H) (D : GaugeRows H) (laws : GaugeLaws D)
    {q : P → F} (mq : MemLp q 2 μP) (read : (fun z => I (q z)) =ᵐ[μP] D.val) :
    ∃ w : energyGraph 6 I,
      (⇑(energyValue I w) =ᵐ[μ6] fun z => D.val (jointTagCoords z)) ∧
      ∀ j : Fin 6, ⇑(energyGradient I j w) =ᵐ[μ6]
        fun z => Fin.addCases D.dx D.dy j (jointTagCoords z) := by
  obtain ⟨v, hv⟩ := flatGraph_of_slices I mq laws.value_mem laws.dx_mem laws.dy_mem
    read laws.x_weak laws.y_weak
  refine ⟨v, hv, ?_⟩
  let J : C6 → P := ⇑jointTagCoords
  have tr : MeasurePreserving J μ6 μP := jointTagCoords_preserving
  let du : Fin 6 → C6 → H := fun j z =>
    Fin.addCases (motive := fun _ => P → H) D.dx D.dy j (J z)
  have dx₆ (i : Fin 3) : MemLp (fun z : C6 => D.dx i (J z)) 2 μ6 :=
    (laws.dx_mem i).comp_measurePreserving tr
  have dy₆ (i : Fin 3) : MemLp (fun z : C6 => D.dy i (J z)) 2 μ6 :=
    (laws.dy_mem i).comp_measurePreserving tr
  have mrows (j : Fin 6) : MemLp (du j) 2 μ6 := by
    refine Fin.addCases (m := 3) (n := 3) (fun i => ?_) (fun i => ?_) j
    · simpa only [du, Fin.addCases_left] using dx₆ i
    · simpa only [du, Fin.addCases_right] using dy₆ i
  have wweak : HasHilbertWeakGradientN (fun z => D.val (jointTagCoords z)) du :=
    jointTag_weakGradient_of_slices (laws.value_mem.locallyIntegrable (by norm_num))
      (fun j => (laws.dx_mem j).locallyIntegrable (by norm_num))
      (fun j => (laws.dy_mem j).locallyIntegrable (by norm_num)) laws.x_weak laws.y_weak
  exact weakGradientN_unique hv
    (fun j => (Lp.memLp (energyGradient I j v)).locallyIntegrable (by norm_num))
    (fun j => (mrows j).locallyIntegrable (by norm_num)) (energyValue_gradient I v) wweak

end FlatState

set_option maxHeartbeats 1500000 in
private theorem gaugeChart_value (hn : 2 ≤ N) (c R : Phys) (ζ : ℝ)
    (cut : FieldTagCutoffs S) (T : K →L[ℂ] K) (w : P) :
    (gaugeChart Γ hn c R ζ cut T).val w =
      (cut.χ (w.1+c)*cut.η (w.2+R)*cuspGauge ζ w.2) • T
        (Γ.twoColumn hn (reducePosition S c+greenProjection S w.1, reducePosition S R+greenProjection S w.2)) := by
  have eqn :
      ((Λ.supercell l hl).lift id (w.1+c), (Λ.supercell l hl).lift id (w.2+R)) =
        (reducePosition S c+greenProjection S w.1, reducePosition S R+greenProjection S w.2) := by
    change (greenProjection S (w.1+c), greenProjection S (w.2+R)) = _
    simp only [reducePosition_eq_greenProjection, greenProjection_add, add_comm]
  change cuspGauge ζ w.2 • Γ.chartYSlice hn T R cut.χ cut.η Γ.cell.ψ (w.1+c) w.2 = _
  simp only [chartYSlice, twoTagChartLift, T.map_smul_of_tower, Γ.twoColumn_eq_twoLevelColumn hn, eqn]
  module

/-- The real evaluation inclusion of the exterior form space into the column space. -/
private abbrev stateGraphInclusion :
    Q₀.Carrier →L[ℝ] K :=
  Q₀.evaluation.restrictScalars ℝ

set_option maxHeartbeats 1600000 in
private theorem gaugeChart_real (hn : 2 ≤ N) (hδ : 0 < δ)
    (ζ : ℝ) (cut : FieldTagCutoffs S) :
    let D := gaugeChart Γ hn c R ζ cut (Γ.twoHoleDepthSmoothMask c R δ last)
    GaugeLaws D ∧ ∃ q : P → Q₀.Carrier, MemLp q 2 μP ∧
      (fun z : P => Q₀.evaluation (q z)) =ᵐ[μP] D.val := by
  let D : GaugeRows K :=
    gaugeChart Γ hn c R ζ cut (Γ.twoHoleDepthSmoothMask c R δ last)
  change GaugeLaws D ∧ ∃ q : P → Q₀.Carrier, MemLp q 2 μP ∧
    (fun z : P => Q₀.evaluation (q z)) =ᵐ[μP] D.val
  have laws : GaugeLaws D :=
    gaugeChart_laws Γ hn c R ζ cut (Γ.twoHoleDepthSmoothMask c R δ last)
  have mv : MemLp (gaugeChart Γ hn c R ζ cut
      (Γ.twoHoleDepthSmoothMask c R δ last)).val 2 μP := laws.value_mem
  have native : ∃ q : P → Q₀.Carrier, MemLp q 2 μP ∧
      (fun z : P => Q₀.evaluation (q z)) =ᵐ[μP]
        (gaugeChart Γ hn c R ζ cut (Γ.twoHoleDepthSmoothMask c R δ last)).val :=
    gaugeChart_form (c := c) (R := R) (δ := δ) (C := C) (last := last)
      (hN := hN) (green := green) Γ Q₀ hn hδ ζ cut mv
  exact ⟨laws, native⟩

set_option maxHeartbeats 1600000 in
private theorem gaugeChart_graph (hn : 2 ≤ N) (hδ : 0 < δ)
    (ζ : ℝ) (cut : FieldTagCutoffs S) :
    let I := stateGraphInclusion Γ Q₀
    let T := Γ.twoHoleDepthSmoothMask c R δ last
    let D := gaugeChart Γ hn c R ζ cut T
    ∃ w : energyGraph 6 I,
      (⇑(energyValue I w) =ᵐ[μ6] fun z => D.val (jointTagCoords z)) ∧
      ∀ j : Fin 6, ⇑(energyGradient I j w) =ᵐ[μ6] fun z =>
        Fin.addCases (motive := fun _ => P → K) D.dx D.dy j (jointTagCoords z) := by
  intro I T D
  have data0 := gaugeChart_real (c := c) (R := R) (δ := δ) (C := C)
    (last := last) (hN := hN) (green := green) Γ Q₀ hn hδ ζ cut
  have data : GaugeLaws D ∧ ∃ q : P → Q₀.Carrier, MemLp q 2 μP ∧
      (fun z : P => I (q z)) =ᵐ[μP] D.val := data0
  obtain ⟨laws, q, mq, qread⟩ := data
  exact flatStateRows (F := Q₀.Carrier) (H := K) I D laws mq qread

set_option maxHeartbeats 2000000 in
/-- The localized two-tag column in the second-tag cusp gauge and its six Cartesian weak
derivatives have a common exterior energy graph at the last mask depth. -/
theorem twoTag_yGauge_stateGraph_rows (hn : 2 ≤ N) (hδ : 0 < δ) (ζ : ℝ)
    (cut : FieldTagCutoffs S) :
    let I := Q₀.evaluation.restrictScalars ℝ
    let T := Γ.twoHoleDepthSmoothMask c R δ last
    let f := Γ.chartYSlice hn T R cut.χ cut.η Γ.cell.ψ
    let d := Γ.chartYSliceD hn T R cut.χ cut.η Γ.cell.ψ
    let F := fun z : P => Γ.twoColumn hn
      (reducePosition S c+greenProjection S z.1, reducePosition S R+greenProjection S z.2)
    let m := fun z : P => cut.χ (z.1+c)*cut.η (z.2+R)
    let ux := fun (j : Fin 3) (z : P) =>
      cuspGauge ζ z.2 • Γ.chartXSliceD hn T c R cut.χ cut.η Γ.cell.ψ z.2 j z.1
    let uy := fun (j : Fin 3) (z : P) => cuspGaugeD ζ (f (z.1+c)) (d (z.1+c)) j z.2
    let u := Fin.addCases (motive := fun _ => P → K) ux uy
    ∃ v : energyGraph 6 I,
      (⇑(energyValue I v) =ᵐ[μ6] fun z =>
        (m (jointTagCoords z)*cuspGauge ζ (jointTagCoords z).2) • T (F (jointTagCoords z))) ∧
      ∀ j : Fin 6, ⇑(energyGradient I j v) =ᵐ[μ6] fun z => u j (jointTagCoords z) := by
  intro I T f d F m ux uy u
  let D : GaugeRows K := gaugeChart Γ hn c R ζ cut T
  have ready : ∃ w : energyGraph 6 I,
      (⇑(energyValue I w) =ᵐ[μ6] fun z => D.val (jointTagCoords z)) ∧
      ∀ j : Fin 6, ⇑(energyGradient I j w) =ᵐ[μ6] fun z =>
        Fin.addCases (motive := fun _ => P → K) D.dx D.dy j (jointTagCoords z) :=
    gaugeChart_graph (c := c) (R := R) (δ := δ) (C := C) (last := last)
      (hN := hN) (green := green) Γ Q₀ hn hδ ζ cut
  obtain ⟨v, hv, hg⟩ := ready
  have vr (z : C6) : D.val (jointTagCoords z) =
      (m (jointTagCoords z)*cuspGauge ζ (jointTagCoords z).2) • T (F (jointTagCoords z)) :=
    gaugeChart_value Γ hn c R ζ cut T (jointTagCoords z)
  have gr (j : Fin 6) (z : C6) :
      Fin.addCases (motive := fun _ => P → K) D.dx D.dy j (jointTagCoords z) =
        u j (jointTagCoords z) := rfl
  refine ⟨v, hv.trans (.of_forall vr), ?_⟩
  exact fun j => (hg j).trans (.of_forall (gr j))

end ThermalCrystals.Ground.GroundCell
