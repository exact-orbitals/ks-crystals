import ThermalCrystals.Ground.PhysicalSupportedColumn
import ThermalCrystals.Ground.GenericAngularPrimaryKinetic

/-! # Physical column and all six derivatives on the varying graph -/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal
namespace ThermalCrystals.Ground
open LiftRegularity GroundCell ColumnEngine TransverseDomain PhysicalBoundary
attribute [local instance] InnerProductSpace.complexToReal
local notation "ν" => (volume : Measure Phys)

section Rows
variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (I : Q →L[ℂ] H) (B : Lp (Q →L[ℝ] Q) ∞ ν) (G : SecondTagDomainAt (I.restrictScalars ℝ) B)
local notation "J" => ContinuousLinearMap.comp (energyValue (n:=3) (I.restrictScalars ℝ)) G.toGraph.toContinuousLinearMap

/-- The seven representatives belong to one mixed-graph vector. In the fibres
the form graph contains each of the three unscaled physical y derivatives. -/
def PhysicalVaryingRows (u : Phys × Phys → H) (ux uy : Fin 3 → Phys × Phys → H) : Prop :=
  ∃ W : energyGraph (F:=G.Carrier) (H:=Column 3 H) 3 J, ∀ᵐ x ∂ν,
    (⇑(energyValue J W x) =ᵐ[ν] fun y => u (x,y)) ∧
    (∀ i, ⇑(energyGradient J i W x) =ᵐ[ν] fun y => ux i (x,y)) ∧
    (∀ i, ⇑(energyGradient (I.restrictScalars ℝ) i (G.toGraph (energyTransverse J W x))) =ᵐ[ν] fun y => uy i (x,y))

theorem physicalVaryingRows_of_supported (inj : Function.Injective I) {Y : Set Phys} (mY : MeasurableSet Y)
    (w : GraphColumn I mY) (dx : Fin 3 → Column 3 (Column 3 H))
    (weak : HasHilbertWeakGradient (graphColumnKinetic I inj mY w) (fun i => dx i))
    {u : Phys × Phys → H} {ux uy : Fin 3 → Phys × Phys → H}
    (rep : ∀ᵐ x ∂ν, (⇑(graphColumnValue I mY w x) =ᵐ[ν] fun y => u (x,y)) ∧
      (∀ i, ⇑(graphColumnDy I mY w i x) =ᵐ[ν] fun y => uy i (x,y)) ∧
      ∀ i, ⇑(lpValue (B:=Column 3 H) (dx i) x) =ᵐ[ν] fun y => ux i (x,y)) :
    PhysicalVaryingRows I B G u ux uy := by
  let W := varyingColumnOfSupported I inj mY B G w dx weak
  have data := varyingColumnOfSupported_data I inj mY B G w dx weak
  refine ⟨W,?_⟩
  filter_upwards [rep,data.2.2,graphColumnKinetic_ae I inj mY w] with x pr de eqv
  refine ⟨?_,?_,?_⟩
  · rw [show energyValue J W=graphColumnKinetic I inj mY w from data.1]
    change ⇑(lpValue (B:=Column 3 H) (graphColumnKinetic I inj mY w) x) =ᵐ[ν] _
    rw [eqv]
    exact pr.1
  · intro i
    rw [show energyGradient J i W=dx i from data.2.1 i]
    exact pr.2.2 i
  · intro i
    change G.toGraph (energyTransverse J W x)=_ at de
    rw [de,supportedEnergyMap_gradient]
    exact pr.2.1 i
end Rows

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1≤l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "ns" => N-2
local notation "P" => Phys × Phys

/-- The mixed-graph vector is built from the actual Γ with the second-site
cusp and exterior cutoffs. Its first and second tag derivatives coincide with
the six representatives used in the signed physical tensor equation. -/
theorem twoColumn_physical_varying_rows (Γ : GroundCell M l hl) (hn : 2≤N)
    {c R : Phys} {δ C a D : ℝ} {K : ℕ → ℝ} {gr : GreenLocalRepresentative S Γ.cell.green}
    {hN : N=ns+2} {Q : Γ.NormingExteriorForm hN gr (greenProjection S c) (greenProjection S R) δ C}
    (F : PhysicalSecondTagFields Q a D K) (ha : 0<a) (hD : 1≤D) (hδ : 0<δ) (cut : FieldTagCutoffs S) :
    let T := twoHoleSmoothMask S ns (greenProjection S c) (greenProjection S R) δ
    let ζ := twoHoleSiteCharge M l hl (greenProjection S R)
    let f := Γ.chartYSlice hn T R cut.χ cut.η Γ.cell.ψ
    let dy := Γ.chartYSliceD hn T R cut.χ cut.η Γ.cell.ψ
    PhysicalVaryingRows Q.evaluation (F.lp 0 Fin.elim0) (F.varyingDomain ha hD)
      (fun z : P => cuspGauge ζ z.2 • f (z.1+c) z.2)
      (fun i z => cuspGauge ζ z.2 • Γ.chartXSliceD hn T c R cut.χ cut.η Γ.cell.ψ z.2 i z.1)
      (fun i z => cuspGaugeD ζ (f (z.1+c)) (dy (z.1+c)) i z.2) := by
  intro T ζ f dy
  have inj : Function.Injective Q.evaluation := physicalEvaluation_injective Q
  obtain ⟨w,dx,weak,phys⟩ := Γ.twoColumn_gauged_physical_chart hn c R hδ Q.evaluation inj Q.mem_domain_iff
    cut MeasurableSet.univ (fun _ _ => mem_univ _)
  apply physicalVaryingRows_of_supported Q.evaluation (F.lp 0 Fin.elim0) (F.varyingDomain ha hD) inj
    MeasurableSet.univ w dx weak
  filter_upwards [phys] with x h
  refine ⟨h.1,h.2.1,fun i => (h.2.2 i).trans (.of_forall fun y => ?_)⟩
  apply congrArg (fun z => cuspGauge ζ y • z)
  rw [map_add]
  simp only [chartXSliceD,chartXSlice,Γ.twoColumn_eq_twoLevelColumn hn,twoColumnGradFirst]
  rfl

end GroundCell
end ThermalCrystals.Ground
