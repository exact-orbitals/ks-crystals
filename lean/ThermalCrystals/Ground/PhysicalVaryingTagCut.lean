import ThermalCrystals.Ground.LiftGraphCut
import ThermalCrystals.Ground.PhysicalSupportedColumn
import ThermalCrystals.Ground.PhysicalSecondTagIMS

/-! # Compact transverse multipliers on the varying physical form domain -/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace BoundedContinuousFunction
namespace ThermalCrystals.Ground
open LiftRegularity ColumnEngine TransverseDomain GroundCell

namespace LiftRegularity
set_option maxHeartbeats 900000
variable {m : ℕ} {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Simultaneous transverse spatial and spectator mask on the varying form carrier. -/
def varyingTagCut (I : F →L[ℝ] H) (inj : Function.Injective I) (χ : Cutoff m)
    (A : F →L[ℝ] F) (K : H →L[ℝ] H) (compat : I.comp A=K.comp I)
    {B : Lp (F →L[ℝ] F) ⊤ (volume : Measure (Space m))}
    (T : SecondTagFormDomain (energyGraph m I) (secondTagVaryingPair I B)) : T.Carrier →L[ℝ] T.Carrier :=
  T.toGraph.symm.toContinuousLinearMap.comp ((tagCutEnergyMap I inj χ).comp
    ((energyMaskMap (m:=m) I inj A K compat).comp T.toGraph.toContinuousLinearMap))

theorem varyingTagCut_graph (I : F →L[ℝ] H) (inj : Function.Injective I) (χ : Cutoff m)
    (A : F →L[ℝ] F) (K : H →L[ℝ] H) (compat : I.comp A=K.comp I)
    {B : Lp (F →L[ℝ] F) ⊤ (volume : Measure (Space m))}
    (T : SecondTagFormDomain (energyGraph m I) (secondTagVaryingPair I B)) (w : T.Carrier) :
    T.toGraph (varyingTagCut I inj χ A K compat T w)=cutEnergy I χ (transverseMask I A K compat (T.toGraph w)) :=
  T.toGraph.apply_symm_apply _

theorem varyingTagCut_compatible (I : F →L[ℝ] H) (inj : Function.Injective I) (χ : Cutoff m)
    (A : F →L[ℝ] F) (K : H →L[ℝ] H) (compat : I.comp A=K.comp I)
    {B : Lp (F →L[ℝ] F) ⊤ (volume : Measure (Space m))}
    (T : SecondTagFormDomain (energyGraph m I) (secondTagVaryingPair I B)) :
    let J := (energyValue I).comp T.toGraph.toContinuousLinearMap
    J.comp (varyingTagCut I inj χ A K compat T)=((tagCutMap χ).comp (K.compLpL 2 volume)).comp J := by
  intro J
  ext w : 1
  change energyValue I (T.toGraph (varyingTagCut I inj χ A K compat T w))=_
  rw [varyingTagCut_graph,cutEnergy_value,transverseMask_value]
  rfl

/-- A real spatial cutoff and a real symmetric spectator multiplier act
symmetrically on the ambient y column. -/
theorem tagCut_mask_symmetric (χ : Cutoff m) (K : H →L[ℝ] H) (sym : K.toLinearMap.IsSymmetric) :
    ((tagCutMap χ).comp (K.compLpL 2 volume)).toLinearMap.IsSymmetric := by
  intro u v
  change inner ℝ (cutColumn χ (K.compLpL 2 volume u)) v=inner ℝ u (cutColumn χ (K.compLpL 2 volume v))
  rw [cutColumn_symmetric,←cutColumn_compLp,←symmetric_column_pair K sym]

end LiftRegularity

section Supported
set_option maxHeartbeats 1000000
variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
attribute [local instance] InnerProductSpace.complexToReal
variable (E : Q →L[ℂ] H) (inj : Function.Injective E) {V : Set Phys} (mV : MeasurableSet V)
variable (B : Lp (Q →L[ℝ] Q) ⊤ (volume : Measure Phys)) (T : SecondTagDomainAt (E.restrictScalars ℝ) B)
local notation "I" => E.restrictScalars ℝ
attribute [local irreducible] graph supported energyGraph

/-- Every varying-domain section supported in V belongs to the original
physical test graph on V, with the same three weak derivatives. -/
theorem mem_supportedToVarying_of_supported (v : T.Carrier)
    (h : energyTransverse I (T.toGraph v) ∈ supported Q mV) :
    v ∈ Set.range (supportedToVarying E inj mV B T) := by
  let u : supported Q mV := ⟨energyTransverse I (T.toGraph v),h⟩
  let d := fun i => energyGradient I i (T.toGraph v)
  let z : Jet (supported Q mV) H := WithLp.toLp 2 (u,WithLp.toLp 2 d)
  have eq : embed E mV u=energyValue I (T.toGraph v) := by
    apply Lp.ext
    exact (embed_ae E mV u).trans ((E.restrictScalars ℝ).coeFn_compLpL (energyTransverse I (T.toGraph v))).symm
  have mem : z∈graph (embed E mV) := by
    apply (mem_graph_iff _ _).mpr
    change HasHilbertWeakGradient (embed E mV u) (fun j => d j)
    rw [eq]
    exact hasHilbertWeakGradientN_three_iff.mp (energyValue_gradient I (T.toGraph v))
  let test : graph (embed E mV) := ⟨z,mem⟩
  refine ⟨test,T.toGraph.injective (energyValue_injective I inj ?_)⟩
  rw [supportedToVarying_graph,supportedEnergyMap_value]
  exact eq

/-- The true form test is admissible as soon as the y bump lies in the
physical chart. Only the value needs its support checked. -/
theorem varyingTagCut_mem_supported (χ : Cutoff 3) (hs : tsupport χ ⊆ V)
    (A : Q →L[ℝ] Q) (K : H →L[ℝ] H) (compat : (E.restrictScalars ℝ).comp A=K.comp I) (v : T.Carrier) :
    varyingTagCut I inj χ A K compat T v ∈ Set.range (supportedToVarying E inj mV B T) := by
  apply mem_supportedToVarying_of_supported
  rw [varyingTagCut_graph (E.restrictScalars ℝ) inj χ A K compat T v,cutEnergy_transverse,mem_supported_iff]
  filter_upwards [cutColumn_ae χ (energyTransverse I (transverseMask I A K compat (T.toGraph v)))] with y e
  intro out
  rw [e,image_eq_zero_of_notMem_tsupport (fun t => out (hs t)),zero_smul]

end Supported
end ThermalCrystals.Ground
