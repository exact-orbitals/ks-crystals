import ThermalCrystals.Ground.PhysicalFrozenCuspModes
import ThermalCrystals.Ground.PhysicalPrincipalGround
import ThermalCrystals.Ground.PhysicalPrincipalProjectedRows

/-! # The doubly gauged original equation with its principal second-site source -/

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology InnerProductSpace ContDiff ENNReal
namespace ThermalCrystals.Ground
open LiftRegularity ColumnEngine GroundCell TransverseDomain PhysicalBoundary
attribute [local instance] InnerProductSpace.complexToReal
variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
variable (E : Q →L[ℂ] H) (inj : Function.Injective E) (B : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys))
    (T : SecondTagDomainAt (E.restrictScalars ℝ) B) {V : Set Phys} (mV : MeasurableSet V)
local notation "I" => E.restrictScalars ℝ
local notation "J" => ContinuousLinearMap.comp (energyValue (n:=3) I) T.toGraph.toContinuousLinearMap
local notation "pr" => ContinuousLinearMap.comp (energyTransverse (n:=3) I) T.toGraph.toContinuousLinearMap
local notation "volY" => (volume : Measure Phys)
set_option maxHeartbeats 2200000

def PrincipalGaugedFrozenModes (b C Z ζ : ℝ) (data : FrozenModeData Q H) : Prop :=
    ∃ W : energyGraph (F:=T.Carrier) (H:=Column 3 H) 3 J, NestedRep (energyValue J W) data.value ∧
    ∃ regular : Column 3 (Column 3 H), NestedRep regular (fun z => data.mass z+C • data.value z-data.drift z+data.commutator z) ∧
    ∃ comm : Column 3 (Column 3 H), NestedRep comm data.commutator ∧
    ∃ r : Column 3 (Column 3 Q), NestedRep r data.remainder ∧
    ∃ s : Column 3 T.Carrier, (∀ᵐ x ∂volY, ∀ θ : T.Carrier, inner ℝ (s x) θ = -inner ℝ (r x) (pr θ)) ∧
    ∀ d (Y : Fin (2*d+1)) (χ : Cutoff (2*d+3)), (∀ x∈ball (0:PartialWaveSpace d) b, ⇑χ=ᶠ[𝓝 x] fun _ => 1) →
      PrincipalGaugedProjectedMode J ((principalSecondTag I ζ C).comp T.toGraph.toContinuousLinearMap) (fun z => ∃ t : PhysicalColumnFormTest E mV, z=supportedToVarying E inj mV B T t)
        d Z b χ (jetColumn (normalizedRealMode d Y comm)) (jetColumn (normalizedRealMode d Y regular)) (jetColumn (normalizedRealMode d Y s))
        (normalizedRealMode d Y (energyTransverse J W)) (normalizedRealMode d Y (energyValue J W))

omit [TopologicalSpace.SeparableSpace H] in
/-- Every actual chart mode has the first-site drift and second-site principal
operator paired with its true doubly gauged state. The residual ambient row
is the projected spectator commutator. -/
theorem GaugedFrozenModes.split_principal {b C Z ζ : ℝ} (data : FrozenModeData Q H)
    (av : GaugedFrozenModes E inj B T mV b C Z data)
    (physical : PhysicalRegularPrincipalDecomposition E B T ζ C data) :
    PrincipalGaugedFrozenModes E inj B T mV b C Z ζ data := by
  obtain ⟨W,hW,reg,hr,r,hr',s,hs,allModes⟩ := av
  refine Exists.elim (physical W reg hW hr) (fun k decomp => ?_)
  have hk := decomp.1
  have id := decomp.2
  let L := (principalSecondTag I ζ C).comp T.toGraph.toContinuousLinearMap
  refine ⟨W,hW,reg,hr,k,hk,r,hr',s,hs,?_⟩
  intro d t χ plateau
  let f := jetColumn (normalizedRealMode d t reg)
  let u := jetColumn (normalizedRealMode d t k)
  have eq := normalizedModeColumn_principal_split L d t (energyTransverse J W) id
  let good := fun z : T.Carrier => ∃ t : PhysicalColumnFormTest E mV, z=supportedToVarying E inj mV B T t
  let S := jetColumn (normalizedRealMode d t s)
  let form := normalizedRealMode d t (energyTransverse J W)
  let value := normalizedRealMode d t (energyValue J W)
  have gm : GaugedProjectedMode J good d Z b χ f S form value := allModes d t χ plateau
  have eq' : ∀ᵐ x ∂volume, f x = u x + L (form x) := eq
  have row := GaugedProjectedMode.split_principal J L good d Z b χ plateau u f S form value
  have applyRow := row eq'
  have finalRow := applyRow gm
  dsimp only [L,good,S,u,f,form,value] at finalRow
  exact finalRow
end ThermalCrystals.Ground
