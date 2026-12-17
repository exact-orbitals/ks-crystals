import ThermalCrystals.Ground.GenericAngularPrimaryKinetic
import ThermalCrystals.Ground.GenericAngularGaugedPlateau

/-! # The genuine tag kinetic traces on interior squared-test plateaus -/

noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open ColumnEngine PhysicalBoundary
open private cd sectorY from ThermalCrystals.Ground.GenericAngularGroundGaugeSlice
open private sectorX from ThermalCrystals.Ground.GenericAngularPrimaryKinetic
open private greenProjection_add from ThermalCrystals.GreenLocalRepresentative
namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1≤l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "K" => ColumnSpace' S (N-2)
local notation "P" => Phys × Phys
local notation "ν" => (volume : Measure P)

private theorem constant_jet {f : Phys → ℝ} {p : Phys} {r : ℝ} (h : f =ᶠ[𝓝 p] fun _ => r) :
    f p=r ∧ (∀ i : Fin 3, cd f i p=0) ∧ ∀ i j : Fin 3, cd (cd f i) j p=0 := by
  have d (i : Fin 3) : cd f i =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [h.gradient] with t a
    change gradient f t i = 0
    rw [a,gradient_fun_const]
    rfl
  exact ⟨h.self_of_nhds,fun i => (d i).self_of_nhds,fun i j => by
    change gradient (cd f i) p j = 0
    rw [(d i).gradient_eq,gradient_fun_const]
    rfl⟩

/-- Both traces on an arbitrary pair of original-chart plateaus, with the
correct −2 first-tag Fourier symbol and the unexpanded y-gauged Hessian.
The same null set works for every cutoff, spectator operator and gauge. -/
theorem twoColumn_gauged_plateau_jets (Γ : GroundCell M l hl) (hn : 2≤N) (c R : Phys) :
    let xy := fun (x y : Phys) => (greenProjection S c+greenProjection S x,greenProjection S R+greenProjection S y)
    let f := fun x y => Γ.twoColumn hn (xy x y)
    let d := fun x (j : Fin 3) y => Γ.twoColumnGradSecond hn j (xy x y)
    let dd := fun x (i j : Fin 3) y => Γ.twoLevelColumn hn (sectorY hn (sectorY hn Γ.cell.ψ i) j) (xy x y)
    ∀ᵐ z : P ∂ν, ∀ (cut : FieldTagCutoffs S) (T : K →L[ℂ] K) (ζ : ℝ),
      (cut.χ =ᶠ[𝓝 (z.1+c)] fun _ => 1) → (cut.η =ᶠ[𝓝 (z.2+R)] fun _ => 1) →
      let g := Γ.chartYSlice hn T R cut.χ cut.η Γ.cell.ψ (z.1+c)
      let dg := Γ.chartYSliceD hn T R cut.χ cut.η Γ.cell.ψ (z.1+c)
      let ddg := Γ.chartYSliceDD hn T R cut.χ cut.η Γ.cell.ψ (z.1+c)
      let xx := Γ.chartXSliceDD hn T c R cut.χ cut.η Γ.cell.ψ z.2
      (∑ i, cuspGauge ζ z.2 • xx i i z.1) =
        (-2:ℝ) • T (cuspGauge ζ z.2 • Γ.twoTagKinFirst hn (xy z.1 z.2)) ∧
      (∀ i, cuspGaugeD ζ g dg i z.2=T (cuspGaugeD ζ (f z.1) (d z.1) i z.2)) ∧
      ∀ i j, cuspGaugeDD ζ g dg ddg i j z.2=T (cuspGaugeDD ζ (f z.1) (d z.1) (dd z.1) i j z.2) := by
  intro xy f d dd
  let X := greenProjection S c
  let Y := greenProjection S R
  have a := ae_twoHoleChart S X Y (Γ.twoLevelColumn_tag_trace hn (tagSlotFirst (n:=N-2) (by omega)))
  filter_upwards [a] with z h
  intro cut T ζ cx cy g dg ddg xx
  obtain ⟨a,da,dda⟩ := constant_jet cx
  obtain ⟨b,db,ddb⟩ := constant_jet cy
  have ec : ((Λ.supercell l hl).lift id (z.1+c),(Λ.supercell l hl).lift id (z.2+R))=xy z.1 z.2 := by
    change (greenProjection S (z.1+c),greenProjection S (z.2+R))=_
    simp only [xy,greenProjection_add,add_comm]
  have ex (i j : Fin 3) : xx i j z.1=T (Γ.twoLevelColumn hn (sectorX hn (sectorX hn Γ.cell.ψ i) j) (xy z.1 z.2)) := by
    simp [xx,chartXSliceDD,chartXSliceD,chartXSlice,twoTagChartLift,a,b,da,dda,ec]
  have e : g z.2=T (f z.1 z.2) := by simp [g,f,chartYSlice,twoTagChartLift,a,b,ec,Γ.twoColumn_eq_twoLevelColumn hn]
  have e₁ (i : Fin 3) : dg i z.2=T (d z.1 i z.2) := by
    simp [dg,d,chartYSliceD,chartYSlice,twoTagChartLift,a,b,db,ec,twoColumnGradSecond]
    rfl
  have e₂ (i j : Fin 3) : ddg i j z.2=T (dd z.1 i j z.2) := by
    simp [ddg,dd,chartYSliceDD,chartYSliceD,chartYSlice,twoTagChartLift,a,b,db,ddb,ec]
  have hkin : (∑ i, Γ.twoLevelColumn hn (sectorX hn (sectorX hn Γ.cell.ψ i) i) (xy z.1 z.2))
      = (-2:ℂ) • Γ.twoTagKinFirst hn (xy z.1 z.2) := h
  refine ⟨?_,?_,?_⟩
  · simp_rw [ex]
    rw [←Finset.smul_sum,←map_sum,hkin,map_smul,show (-2:ℂ)=((-2:ℝ):ℂ) by norm_num,Complex.coe_smul,T.map_smul_of_tower]
    module
  · intro i
    simp only [cuspGaugeD,e,e₁,T.map_smul_of_tower,map_add]
  · intro i j
    simp only [cuspGaugeDD,cuspGaugeD,e,e₁,e₂,T.map_smul_of_tower,map_add]

end GroundCell
end ThermalCrystals.Ground
