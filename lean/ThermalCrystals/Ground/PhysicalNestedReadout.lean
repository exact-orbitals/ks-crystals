import ThermalCrystals.Ground.PhysicalFrozenToMode
import ThermalCrystals.Ground.PhysicalFrozenTestCore

/-! # Recovery of joint physical form representatives from the varying graph -/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal
namespace ThermalCrystals.Ground
open LiftRegularity ColumnEngine GroundCell TransverseDomain
attribute [local instance] InnerProductSpace.complexToReal
local notation "volY" => (volume : Measure Phys)
local notation "P" => Phys × Phys
local notation "volP" => (volume : Measure P)

section
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable (I : E →L[ℝ] H) (B : Lp (E →L[ℝ] E) ∞ volY) (G : SecondTagDomainAt I B)
local notation "J" => ContinuousLinearMap.comp (energyValue (n:=3) I) G.toGraph.toContinuousLinearMap
local notation "pr" => ContinuousLinearMap.comp (energyTransverse (n:=3) I) G.toGraph.toContinuousLinearMap

/-- Equality of the ambient sections determines the form-norm representative
by injectivity. The frozen operator and all three fibre derivatives can then
be read off on the same full-measure set of first-tag coordinates. -/
theorem frozen_nested_readout (inj : Function.Injective I) (W : energyGraph (F:=G.Carrier) (H:=Column 3 H) 3 J)
    {u : P → H} {U : P → E} {uy : Fin 3 → P → H}
    (hW : NestedRep (energyValue J W) u)
    (hu : (fun z => I (U z)) =ᵐ[volP] u)
    (hy : ∀ᵐ x ∂volY, ∀ i, ⇑(energyGradient I i (G.toGraph (energyTransverse J W x))) =ᵐ[volY] fun y => uy i (x,y))
    {B₀ : Phys → E →L[ℝ] E} (hB : ⇑B =ᵐ[volY] B₀) :
    (∀ᵐ x ∂volY, ⇑(pr (energyTransverse J W x)) =ᵐ[volY] fun y => U (x,y)) ∧
    NestedRep (frozenTensorFormRow I B G (energyTransverse J W)) (fun z => B₀ z.2 (U z)) ∧
    (∀ i, NestedRep (frozenTensorYDerivative I B G i (energyTransverse J W)) (uy i)) := by
  let w := energyTransverse J W
  have au := Measure.ae_ae_of_ae_prod (μ:=volY) (ν:=volY) (p:=fun z => I (U z)=u z) hu
  have value : (energyValue J W : Column 3 (Column 3 H)) =ᵐ[volY] fun x => J (w x) := (J).coeFn_compLpL w
  have forms : ∀ᵐ x ∂volY, ⇑(pr (w x)) =ᵐ[volY] fun y => U (x,y) := by
    filter_upwards [hW,value,au] with x phys row raw
    have ey : ⇑(J (w x)) =ᵐ[volY] fun y => I (pr (w x) y) := I.coeFn_compLpL (pr (w x))
    filter_upwards [phys,ey,raw] with y left eqn right
    apply inj
    exact eqn.symm.trans (by rw [←row,left,right])
  let L := (secondTagFormAction B).comp pr
  have er : ⇑(frozenTensorFormRow I B G w) =ᵐ[volY] fun x => L (w x) := L.coeFn_compLpL w
  refine ⟨forms,?_,?_⟩
  · filter_upwards [forms,er] with x fx rx
    rw [rx]
    filter_upwards [secondTagFormAction_ae B (pr (w x)),fx,hB] with y sy uh by'
    change secondTagFormAction B (pr (w x)) y=_
    rw [sy,uh,by']
  · intro i
    let L := (energyGradient I i).comp G.toGraph.toContinuousLinearMap
    have ey : ⇑(frozenTensorYDerivative I B G i w) =ᵐ[volY] fun x => L (w x) := L.coeFn_compLpL w
    filter_upwards [hy,ey] with x px ex
    rw [ex]
    exact px i
end

section
variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (E : Q →L[ℂ] H) (inj : Function.Injective E) {V : Set Phys} (mV : MeasurableSet V)
    (B : Lp (Q →L[ℝ] Q) ∞ volY) (G : SecondTagDomainAt (E.restrictScalars ℝ) B)
local notation "I" => E.restrictScalars ℝ
local notation "J" => ContinuousLinearMap.comp (energyValue (n:=3) I) G.toGraph.toContinuousLinearMap
local notation "pr" => ContinuousLinearMap.comp (energyTransverse (n:=3) I) G.toGraph.toContinuousLinearMap

/-- No spectator projection is applied to an admitted fixed test. Its form
value, kinetic value, and all three derivatives are the original ones. -/
theorem supported_fixed_test_data (t : PhysicalColumnFormTest E mV) :
    let θ := supportedToVarying E inj mV B G t
    J θ=embed E mV t.val.fst ∧ pr θ=t.val.fst.val ∧
    ∀ i, energyGradient I i (G.toGraph θ)=t.val.snd i := by
  intro θ
  have e : G.toGraph θ=supportedEnergyMap E mV inj t := supportedToVarying_graph E inj mV B G t
  refine ⟨supportedToVarying_value E inj mV B G t,?_,?_⟩
  · change energyTransverse I (G.toGraph θ)=_
    rw [e,supportedEnergyMap_transverse]
  · intro i
    rw [e,supportedEnergyMap_gradient]
end
end ThermalCrystals.Ground
