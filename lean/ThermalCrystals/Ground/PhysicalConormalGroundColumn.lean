import ThermalCrystals.Ground.PhysicalConormalColumn
import ThermalCrystals.Ground.PhysicalGroundFrozenSources

/-! # Physical representatives of the normalized conormal graph column -/

noncomputable section
open MeasureTheory Set
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1≤l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "ns" => N-2
local notation "K" => ColumnSpace' S ns
local notation "μ" => (volume : Measure Phys)
local notation "P" => Phys × Phys

/-- The value and six derivatives of the original doubly tagged column with its
exterior cutoff and second-site cusp gauge, in displacement coordinates. -/
structure ConormalGaugedJet (V : Type*) where
  value : P → V
  dx : Fin 3 → P → V
  dy : Fin 3 → P → V

def conormalGroundJet (Γ : GroundCell M l hl) (hn : 2≤N) (c R : Phys) (cut : FieldTagCutoffs S)
    (T : K →L[ℂ] K) (ζ : ℝ) : ConormalGaugedJet K where
  value z := cuspGauge ζ z.2 • Γ.chartYSlice hn T R cut.χ cut.η Γ.cell.ψ (z.1+c) z.2
  dx i z := cuspGauge ζ z.2 • Γ.chartXSliceD hn T c R cut.χ cut.η Γ.cell.ψ z.2 i z.1
  dy i z := cuspGaugeD ζ (Γ.chartYSlice hn T R cut.χ cut.η Γ.cell.ψ (z.1+c))
    (Γ.chartYSliceD hn T R cut.χ cut.η Γ.cell.ψ (z.1+c)) i z.2

theorem conormalGroundJet_value (Γ : GroundCell M l hl) (hn : 2≤N) (c R : Phys) (cut : FieldTagCutoffs S)
    (T : K →L[ℂ] K) (ζ : ℝ) (z : P) :
    (Γ.conormalGroundJet hn c R cut T ζ).value z=(cut.χ (z.1+c)*cut.η (z.2+R)*cuspGauge ζ z.2) •
      T (Γ.twoColumn hn (greenProjection S c+greenProjection S z.1,greenProjection S R+greenProjection S z.2)) := by
  change cuspGauge ζ z.2 • Γ.chartYSlice hn T R cut.χ cut.η Γ.cell.ψ (z.1+c) z.2=_
  rw [Γ.chartYSlice_physical_ground hn c R cut T z,smul_smul,mul_comm (cuspGauge ζ z.2)]

attribute [local irreducible] graph supported embed
set_option synthInstance.maxHeartbeats 95000
set_option maxHeartbeats 750000

/-- A single normalized graph column realizes all seven physical representatives
in the original signed equation. The gradient statement includes both tag cutoffs. -/
theorem exists_conormalGroundJet_graph (Γ : GroundCell M l hl) (hn : 2≤N) (c R : Phys) {δ C α : ℝ}
    (hδ : 0<δ) (ha : 0<α) {gr : GreenLocalRepresentative S Γ.cell.green} {hN : N=ns+2}
    (Q : Γ.NormingExteriorForm hN gr (greenProjection S c) (greenProjection S R) δ C)
    (cut : FieldTagCutoffs S) {Y₀ : Set Phys} (mY : MeasurableSet Y₀) (inside : ∀ y, y+R∈tsupport cut.η → y∈Y₀) :
    let E := conormalEvaluation Q α
    let A := Γ.conormalGroundJet hn c R cut (twoHoleSmoothMask S ns (greenProjection S c) (greenProjection S R) δ)
      (twoHoleSiteCharge M l hl (greenProjection S R))
    ∃ w : GraphColumn E mY, ∃ D : Fin 3 → Lp (Lp K 2 μ) 2 μ,
      HasHilbertWeakGradient (lpValue (B:=Lp K 2 μ) (graphColumnKinetic E (conormalEvaluation_injective Q ha) mY w))
        (fun i => lpValue (B:=Lp K 2 μ) (D i)) ∧
      ∀ᵐ x ∂μ, (lpValue (B:=K) (graphColumnValue E mY w x) =ᵐ[μ] fun y => A.value (x,y)) ∧
        (∀ i, lpValue (B:=K) (graphColumnDy E mY w i x) =ᵐ[μ] fun y => A.dy i (x,y)) ∧
        ∀ i, lpValue (B:=K) (lpValue (B:=Lp K 2 μ) (D i) x) =ᵐ[μ] fun y => A.dx i (x,y) := by
  intro E A
  obtain ⟨w,D,weak,read⟩ := Γ.twoColumn_conormal_graph hn c R hδ ha Q cut mY inside
  refine ⟨w,D,weak,?_⟩
  filter_upwards [read] with x h
  refine ⟨h.1,h.2.1,fun i => (h.2.2 i).trans (.of_forall fun y => ?_)⟩
  change _=cuspGauge _ y • Γ.chartXSliceD hn _ c R cut.χ cut.η Γ.cell.ψ y i x
  apply congrArg (fun v : K => cuspGauge _ y • v)
  rw [map_add]
  simp only [chartXSliceD,chartXSlice,Γ.twoColumn_eq_twoLevelColumn hn,twoColumnGradFirst]
  rfl

end ThermalCrystals.Ground.GroundCell
