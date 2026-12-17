import ThermalCrystals.Ground.PhysicalRealFrozenBalance
import ThermalCrystals.Ground.PhysicalNestedReadout

/-! # The original physical equation on the curried varying transverse graph -/

noncomputable section
open MeasureTheory Set Filter Metric Topology
open scoped ContDiff InnerProductSpace ENNReal
namespace ThermalCrystals.Ground
open LiftRegularity ColumnEngine GroundCell TransverseDomain PhysicalBoundary
attribute [local instance] InnerProductSpace.complexToReal
local notation "P" => Phys × Phys
local notation "volY" => (volume : Measure Phys)
local notation "volP" => (volume : Measure P)

section Generic
variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (E : Q →L[ℂ] H) (inj : Function.Injective E) (B : Lp (Q →L[ℝ] Q) ∞ volY)
    (G : SecondTagDomainAt (E.restrictScalars ℝ) B)
local notation "I" => E.restrictScalars ℝ
local notation "J" => ContinuousLinearMap.comp (energyValue (n:=3) I) G.toGraph.toContinuousLinearMap
local notation "pr" => ContinuousLinearMap.comp (energyTransverse (n:=3) I) G.toGraph.toContinuousLinearMap

/-- The curried physical equation on every admitted fixed transverse vector.
The kinetic and form-dual sources have one representative each across tests. -/
def PhysicalFrozenChartLaw {V : Set Phys} (mV : MeasurableSet V) (b C : ℝ) (D : FrozenModeData Q H) : Prop :=
  ∃ W : energyGraph (F:=G.Carrier) (H:=Column 3 H) 3 J,
    NestedRep (energyValue J W) D.value ∧ (∀ i, NestedRep (energyGradient J i W) (D.dx i)) ∧
    (∀ i, NestedRep (frozenTensorYDerivative I B G i (energyTransverse J W)) (D.dy i)) ∧
    ∃ ambient : Column 3 (Column 3 H), NestedRep ambient (D.ambient C) ∧
    ∃ r : Column 3 (Column 3 Q), NestedRep r D.remainder ∧
    ∃ s : Column 3 G.Carrier, (∀ᵐ x ∂volY, ∀ θ : G.Carrier, inner ℝ (s x) θ = -inner ℝ (r x) (pr θ)) ∧
    ∀ (φ : Phys → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 b →
    ∀ t : PhysicalColumnFormTest E mV,
      let θ := supportedToVarying E inj mV B G t
      inner ℝ (∫ x, φ x • energyTransverse J W x) θ +
        (1/2:ℝ)*inner ℝ (modeKinetic φ (fun i => energyGradient J i W)) (J θ) =
          inner ℝ (∫ x, φ x • ambient x) (J θ)+inner ℝ (∫ x, φ x • s x) θ

set_option maxHeartbeats 1400000 in
theorem physicalFrozenChartLaw_of_tests {V : Set Phys} (mV : MeasurableSet V) (b C : ℝ)
    (D : FrozenModeData Q H) (U : P → Q) (ev : (fun z => E (U z)) =ᵐ[volP] D.value)
    {B₀ : Phys → Q →L[ℝ] Q} (coeff : ⇑B =ᵐ[volY] B₀)
    (fr : ∀ z, D.frozen z=B₀ z.2 (U z))
    (rows : PhysicalVaryingRows E B G D.value D.dx D.dy)
    (amb : ∃ a : Column 3 (Column 3 H), NestedRep a (D.ambient C))
    (src : NestedDualSource I B G D.remainder)
    (orig : ∀ (φ : Phys → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ⊆ball 0 b →
      ∀ t : PhysicalColumnFormTest E mV,
        D.realTest C φ (embed E mV t.val.fst) (fun i => t.val.snd i) t.val.fst.val) :
    PhysicalFrozenChartLaw E inj B G mV b C D := by
  obtain ⟨W,rep⟩ := rows
  have val : NestedRep (energyValue J W) D.value := rep.mono fun _ h => h.1
  have xrow i : NestedRep (energyGradient J i W) (D.dx i) := rep.mono fun _ h => h.2.1 i
  have ground := frozen_nested_readout I B G inj W val ev (rep.mono fun _ h => h.2.2) coeff
  have hf : NestedRep (frozenTensorFormRow I B G (energyTransverse J W)) D.frozen :=
    ground.2.1.mono fun x hx => hx.trans (.of_forall fun y => (fr (x,y)).symm)
  obtain ⟨a,ha⟩ := amb
  obtain ⟨r,hr,s,hs⟩ := src
  refine ⟨W,val,xrow,ground.2.2,a,ha,r,hr,s,hs,?_⟩
  intro φ sφ cφ fx t θ
  have test := supported_fixed_test_data E inj mV B G t
  have v : ⇑(J θ) =ᵐ[volY] ⇑(embed E mV t.val.fst) := test.1 ▸ .rfl
  have q : ⇑(pr θ) =ᵐ[volY] ⇑(t.val.fst.val) := test.2.1 ▸ .rfl
  have dy (i : Fin 3) : ⇑(energyGradient I i (G.toGraph θ)) =ᵐ[volY] ⇑(t.val.snd i) := test.2.2 i ▸ .rfl
  have h := orig φ sφ cφ fx t
  exact frozen_tensor_to_mode I B G φ sφ cφ (energyTransverse J W) (fun i => energyGradient J i W) a r s θ
    D.dx D.dy D.frozen D.remainder (D.ambient C) (embed E mV t.val.fst) (fun i => t.val.snd i) t.val.fst.val
    xrow ground.2.2 hf hr ha v dy q (hs.mono fun _ h => h θ) h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
end Generic

end ThermalCrystals.Ground
