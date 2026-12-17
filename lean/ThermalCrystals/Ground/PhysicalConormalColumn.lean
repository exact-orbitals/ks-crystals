import ThermalCrystals.Ground.PhysicalConormalGate
import ThermalCrystals.Ground.GenericAngularGaugedChart

/-! # The original gauged two-tag column in the normalized conormal graph -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} {Γ : GroundCell M l hl}
local notation "S" => Λ.supercell l hl
local notation "μ" => (volume : Measure Phys)

theorem conormalEvaluation_domain {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative S Γ.cell.green}
    {X Y : Cell} {δ C : ℝ} (Q : Γ.NormingExteriorForm hN gr X Y δ C) {α : ℝ} (ha : 0<α) (v : ColumnSpace' S n) :
    TwoHoleFormDomain X Y δ v ↔ ∃ q, conormalEvaluation Q α q=v := by
  apply (Q.mem_domain_iff v).trans
  have pos := (Real.sqrt_pos.mpr ha).ne'
  constructor
  · rintro ⟨q,rfl⟩
    refine ⟨(Real.sqrt α)⁻¹ • q,?_⟩
    change Real.sqrt α • Q.evaluation ((Real.sqrt α)⁻¹ • q)=Q.evaluation q
    rw [Q.evaluation.map_smul_of_tower,smul_smul,mul_inv_cancel₀ pos,one_smul]
  · rintro ⟨q,rfl⟩
    exact ⟨Real.sqrt α • q,Q.evaluation.map_smul_of_tower ..⟩

local notation "N" => M.q*l^3
local notation "ns" => N-2
local notation "K" => ColumnSpace' S ns

/-- The kinetic value of the normalized graph is the actual exterior-masked
ground-state column after the second-site cusp gauge. Its six Cartesian partials
are the six native sector derivatives on the chosen physical chart. -/
theorem twoColumn_conormal_graph (Γ : GroundCell M l hl) (hn : 2≤N) (c R : Phys) {δ C α : ℝ} (hδ : 0<δ) (ha : 0<α)
    {gr : GreenLocalRepresentative S Γ.cell.green} {hN : N=ns+2}
    (Q : Γ.NormingExteriorForm hN gr (greenProjection S c) (greenProjection S R) δ C)
    (cut : FieldTagCutoffs S) {Y₀ : Set Phys} (mY : MeasurableSet Y₀) (inside : ∀ y, y+R∈tsupport cut.η → y∈Y₀) :
    let ζ := twoHoleSiteCharge M l hl (greenProjection S R)
    let T := twoHoleSmoothMask S ns (greenProjection S c) (greenProjection S R) δ
    let f := Γ.chartYSlice hn T R cut.χ cut.η Γ.cell.ψ
    let d := Γ.chartYSliceD hn T R cut.χ cut.η Γ.cell.ψ
    let dx := fun i p => twoTagChartLift S (fun x => gradient cut.χ x i) cut.η (Γ.twoColumn hn) p +
      twoTagChartLift S cut.χ cut.η (Γ.twoColumnGradFirst hn i) p
    ∃ w : GraphColumn (conormalEvaluation Q α) mY, ∃ D : Fin 3 → Lp (Lp K 2 μ) 2 μ,
      HasHilbertWeakGradient (lpValue (B:=Lp K 2 μ) (graphColumnKinetic (conormalEvaluation Q α) (conormalEvaluation_injective Q ha) mY w)) (fun i => lpValue (B:=Lp K 2 μ) (D i)) ∧
      ∀ᵐ x ∂μ,
        (lpValue (B:=K) (graphColumnValue (conormalEvaluation Q α) mY w x) =ᵐ[μ] fun y => cuspGauge ζ y • f (x+c) y) ∧
        (∀ i, lpValue (B:=K) (graphColumnDy (conormalEvaluation Q α) mY w i x) =ᵐ[μ] cuspGaugeD ζ (f (x+c)) (d (x+c)) i) ∧
        ∀ i, lpValue (B:=K) (lpValue (B:=Lp K 2 μ) (D i) x) =ᵐ[μ] fun y => cuspGauge ζ y • T (dx i (x+c,y+R)) :=
  Γ.twoColumn_gauged_physical_chart (Q:=Q.Carrier) hn c R hδ (conormalEvaluation Q α) (conormalEvaluation_injective Q ha)
    (conormalEvaluation_domain Q ha) cut mY inside

end ThermalCrystals.Ground.GroundCell
