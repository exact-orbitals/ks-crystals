import ThermalCrystals.Ground.PhysicalGaugedJoint
import ThermalCrystals.Ground.PhysicalFrozenSource
import ThermalCrystals.Ground.GenericAngularGaugedFirstNorm

/-! # The ambient and form-valued sources of the true frozen equation -/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal
namespace ThermalCrystals.Ground
open ColumnEngine TransverseDomain GroundCell PhysicalBoundary LiftRegularity
open private dir_prod_top from ThermalCrystals.Ground.GenericAngularGaugedProduct
open private greenProjection_add from ThermalCrystals.GreenLocalRepresentative
attribute [local instance] InnerProductSpace.complexToReal
attribute [local instance 2200] IsScalarTower.left
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000
local notation "P" => Phys × Phys
local notation "μ" => (volume : Measure P)
local notation "ν" => (volume : Measure Phys)

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1≤l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "ns" => N-2
local notation "Kₛ" => ColumnSpace' S ns

/-- The original displacement chart has the same ambient value before and
after the joint change of variables, including either pole at the centre. -/
theorem chartYSlice_physical_ground (Γ : GroundCell M l hl) (hn : 2≤N) (c R : Phys)
    (cut : FieldTagCutoffs S) (T : Kₛ →L[ℂ] Kₛ) (z : P) :
    Γ.chartYSlice hn T R cut.χ cut.η Γ.cell.ψ (z.1+c) z.2 =
    (cut.χ (z.1+c)*cut.η (z.2+R)) •
      T (Γ.twoColumn hn (greenProjection S c+greenProjection S z.1,greenProjection S R+greenProjection S z.2)) := by
  have eqn : ((Λ.supercell l hl).lift id (z.1+c),(Λ.supercell l hl).lift id (z.2+R)) =
      (greenProjection S c+greenProjection S z.1,greenProjection S R+greenProjection S z.2) := by
    change (greenProjection S (z.1+c),greenProjection S (z.2+R))=_
    simp only [greenProjection_add,add_comm]
  simp only [chartYSlice,twoTagChartLift,T.map_smul_of_tower,Γ.twoColumn_eq_twoLevelColumn hn,eqn]

/-- The first pole, the drift of the second site, and both scalar shifts
define one signed nested L² ambient source for the actual masked ket. -/
theorem twoColumn_frozen_ambient_source (Γ : GroundCell M l hl) (hn : 2≤N) (c R : Phys)
    (C Z ζ : ℝ) (cut : FieldTagCutoffs S) (T : Kₛ →L[ℂ] Kₛ) :
    let f := Γ.chartYSlice hn T R cut.χ cut.η Γ.cell.ψ
    let dy := Γ.chartYSliceD hn T R cut.χ cut.η Γ.cell.ψ
    let u := fun z : P => cuspGauge ζ z.2 • f (z.1+c) z.2
    let uy := fun i (z : P) => cuspGaugeD ζ (f (z.1+c)) (dy (z.1+c)) i z.2
    let drift := fun z : P => ζ • ∑ i : Fin 3, cuspDirection i z.2 • uy i z
    let pole := fun z : P => (Z/‖z.1‖) • u z
    let mass := fun z : P => (ζ^2/2) • u z
    let src := fun z => pole z+mass z+C • u z-drift z
    MemLp pole 2 μ ∧ MemLp drift 2 μ ∧ MemLp mass 2 μ ∧ MemLp src 2 μ ∧
    ∃ G : Column 3 (Column 3 Kₛ), ∀ᵐ x ∂ν, lpValue (B:=Kₛ) (lpValue (B:=Column 3 Kₛ) G x)=ᵐ[ν] fun y => src (x,y) := by
  intro f dy u uy drift pole mass src
  have norms := Γ.twoColumn_yGauge_joint_H1_norms hn T c R ζ cut
  have orig := Γ.twoColumn_yGauge_product_integrable hn c R Z ζ cut T 0 (MemLp.zero : MemLp (0:P→Kₛ) 2 μ)
  have mp := (orig.1 _ (Or.inr (Or.inl rfl))).1
  have p : MemLp pole 2 μ := mp.ae_eq (.of_forall fun z => by
    change (cut.χ (z.1+c)*cut.η (z.2+R)) • T (cuspGauge ζ z.2 • ((Z/‖z.1‖) • _)) =
      (Z/‖z.1‖) • (cuspGauge ζ z.2 • Γ.chartYSlice hn T R cut.χ cut.η Γ.cell.ψ (z.1+c) z.2)
    rw [Γ.chartYSlice_physical_ground hn c R cut T z]
    simp only [T.map_smul_of_tower]
    module)
  have d : MemLp drift 2 μ := (memLp_finsetSum (Finset.univ : Finset (Fin 3))
    (fun i _ => (dir_prod_top i).smul (norms.2.2 i))).const_smul ζ
  have m : MemLp mass 2 μ := norms.1.const_smul (ζ^2/2)
  have ms : MemLp src 2 μ := ((p.add m).add (norms.1.const_smul C)).sub d
  exact ⟨p,d,m,ms,exists_curry_physical_L2 ms⟩

section
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable (I : E →L[ℝ] H) (B : Lp (E →L[ℝ] E) ∞ ν) (T : SecondTagDomainAt I B)
local notation "proj" => ContinuousLinearMap.comp (energyTransverse (n:=3) I) T.toGraph.toContinuousLinearMap

/-- One nested L² representative of the remainder and its negative form dual
on the very same second-tag graph. -/
def NestedDualSource (f : P → E) : Prop :=
  ∃ r : Column 3 (Column 3 E), (∀ᵐ x ∂ν, ⇑(r x) =ᵐ[ν] fun y => f (x,y)) ∧
    ∃ s : Column 3 T.Carrier, ∀ᵐ x ∂ν, ∀ θ : T.Carrier, inner ℝ (s x) θ = -inner ℝ (r x) (proj θ)

private theorem nestedDualSource_of_curry (f : P → E) (r : Column 3 (Column 3 E))
    (rep : ∀ᵐ x ∂ν, ⇑(r x) =ᵐ[ν] fun y => f (x,y)) : NestedDualSource I B T f := by
  let L := -(proj).adjoint
  refine ⟨r,rep,L.compLpL 2 ν r,?_⟩
  filter_upwards [L.coeFn_compLpL r] with x hx
  intro θ
  rw [hx]
  change inner ℝ (-((proj).adjoint (r x))) θ=_
  rw [inner_neg_left,ContinuousLinearMap.adjoint_inner_left]
end

/-- The form source is the negative of the true potential variation, paired
through the adjoint of the physical evaluation into the y form component. -/
theorem signed_remainder_source {Γ : GroundCell M l hl} {n : ℕ} {hN : N=n+2}
    {gr : GreenLocalRepresentative S Γ.cell.green} {X Y : Cell} {δ C a b D : ℝ} {K : ℕ → ℝ}
    {Q : Γ.NormingExteriorForm hN gr X Y δ C} (F : PhysicalSecondTagFields Q a D K)
    (G : FullSpectatorFields Q b K) (ha : 0<a) (hD : 1≤D) (U : Lp Q.Carrier 2 μ) :
    NestedDualSource (Q.evaluation.restrictScalars ℝ) (F.lp 0 Fin.elim0) (F.varyingDomain ha hD)
      (fun z => G.remainder 0 Fin.elim0 z (U z)) := by
  let _ : TopologicalSpace.SeparableSpace Q.Carrier := separable_of_embedding Q.evaluation (physicalEvaluation_injective Q)
  obtain ⟨r,rep⟩ := exists_curry_physical_L2 (G.remainder_memLp 0 Fin.elim0 (Lp.memLp U))
  exact nestedDualSource_of_curry _ _ _ _ r rep

end GroundCell
end ThermalCrystals.Ground
