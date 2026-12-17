import ThermalCrystals.Ground.PhysicalPrincipalProjection
import ThermalCrystals.Ground.PhysicalGroundModeEntry
import ThermalCrystals.Ground.GenericAngularGroundGraphTest
import ThermalCrystals.Ground.PhysicalLiftedCuspLocalData

/-! # The signed principal source on the common physical second-tag graph -/

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal InnerProductSpace Topology
namespace ThermalCrystals.Ground
open GroundCell ColumnEngine LiftRegularity PhysicalBoundary TransverseDomain
attribute [local instance] InnerProductSpace.complexToReal
local notation "ν" => (volume : Measure Phys)
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 100000
section
variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (E : Q →L[ℂ] H) (inj : Function.Injective E) (B : Lp (Q →L[ℝ] Q) ∞ ν)
    (G : SecondTagDomainAt (E.restrictScalars ℝ) B) {V : Set Phys} (mV : MeasurableSet V)
local notation "I" => E.restrictScalars ℝ
local notation "J" => ContinuousLinearMap.comp (energyValue (n:=3) I) G.toGraph.toContinuousLinearMap

include inj in
/-- Equality of the physical values determines the mixed graph, including all
three second-tag weak derivatives on the same form representative. -/
theorem PhysicalVaryingRows.transverse_gradients {data : FrozenModeData Q H}
    (rows : PhysicalVaryingRows E B G data.value data.dx data.dy)
    (W : energyGraph (F:=G.Carrier) (H:=Column 3 H) 3 J) (hW : NestedRep (energyValue J W) data.value) :
    ∀ i, NestedRep (frozenTensorYDerivative I B G i (energyTransverse J W)) (data.dy i) := by
  obtain ⟨W₀,val⟩ := rows
  have jinj : Function.Injective J := (energyValue_injective (m:=3) I inj).comp G.toGraph.injective
  have weq : W=W₀ := energyValue_injective (m:=3) J jinj (Lp.ext ((hW.and val).mono fun _ row =>
    Lp.ext (row.1.trans row.2.1.symm)))
  subst W₀
  intro i
  let A := (energyGradient I i).comp G.toGraph.toContinuousLinearMap
  filter_upwards [val,A.coeFn_compLpL (energyTransverse J W)] with x v ex
  change frozenTensorYDerivative I B G i (energyTransverse J W) x = _ at ex
  rw [ex]
  exact v.2.2 i

/-- Source data on the physical graph, with the spectator commutator identified
before the harmonic index, lifted dimension or x cutoff is selected. -/
def PhysicalRegularPrincipalDecomposition (ζ C : ℝ) (data : FrozenModeData Q H) : Prop :=
  ∀ (W : energyGraph (F:=G.Carrier) (H:=Column 3 H) 3 J) (reg : Column 3 (Column 3 H)),
    NestedRep (energyValue J W) data.value →
    NestedRep reg (fun z => data.mass z+C • data.value z-data.drift z+data.commutator z) →
    ∃ k : Column 3 (Column 3 H), NestedRep k data.commutator ∧
      reg=k+((principalSecondTag I ζ C).comp G.toGraph.toContinuousLinearMap).compLpL 2 ν (energyTransverse J W)

include inj in
set_option maxHeartbeats 1400000 in
theorem physicalRegularPrincipalDecomposition_of_rows (ζ C : ℝ) (data : FrozenModeData Q H)
    (rows : PhysicalVaryingRows E B G data.value data.dx data.dy)
    (mass : ∀ z, data.mass z=(ζ^2/2) • data.value z)
    (drift : ∀ z, data.drift z=ζ • ∑ i : Fin 3, cuspDirection i z.2 • data.dy i z) :
    PhysicalRegularPrincipalDecomposition E B G ζ C data := by
  intro W reg hv hr
  apply nested_principalSecondTag_split I B G ζ C W data reg hv (PhysicalVaryingRows.transverse_gradients E inj B G rows W hv) mass _ hr
  intro z
  rw [drift,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_smul,liftDriftComponent,cuspDirection,div_eq_mul_inv,mul_comm (z.2 i)]

end

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1≤l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "ns" => N-2

/-- The actual ground two-column data satisfy the principal source decomposition
at both physical centres for every cutoff at positive physical width. -/
theorem twoColumn_physical_principal_source (Γ : GroundCell M l hl) (hn : 2≤N)
    {c R : Phys} {δ C a b D : ℝ} {K : ℕ → ℝ} {gr : GreenLocalRepresentative S Γ.cell.green}
    {hN : N=ns+2} {Q : Γ.NormingExteriorForm hN gr (greenProjection S c) (greenProjection S R) δ C}
    (F : PhysicalSecondTagFields Q a D K) (G : FullSpectatorFields Q b K)
    (ha : 0<a) (hD : 1≤D) (hδ : 0<δ) (cut : FieldTagCutoffs S) (U : Lp Q.Carrier 2 (volume : Measure (Phys × Phys))) :
    PhysicalRegularPrincipalDecomposition Q.evaluation (F.lp 0 Fin.elim0) (F.varyingDomain ha hD)
      (twoHoleSiteCharge M l hl (greenProjection S R)) C (Γ.physicalFrozenModeData hn F G cut U) := by
  apply physicalRegularPrincipalDecomposition_of_rows Q.evaluation (physicalEvaluation_injective Q) _ _
    (twoHoleSiteCharge M l hl (greenProjection S R)) C (Γ.physicalFrozenModeData hn F G cut U)
    (Γ.twoColumn_physical_varying_rows hn F ha hD hδ cut) (fun _ => rfl) (fun _ => rfl)
end GroundCell

section
variable {F E : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

end
end ThermalCrystals.Ground
