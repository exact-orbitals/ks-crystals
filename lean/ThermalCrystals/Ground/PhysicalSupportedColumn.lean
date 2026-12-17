import ThermalCrystals.Ground.PhysicalSupportedEnergy

/-! # The supported second-site-gauged ground column on the varying y graph -/

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace ENNReal
namespace ThermalCrystals.Ground
open ColumnEngine TransverseDomain LiftRegularity GroundCell PhysicalBoundary

section
private def mapColumn {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : U →L[ℝ] V) (u : Column 3 U) : Column 3 V := L.compLpL 2 volume u

private theorem mapColumn_ae {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : U →L[ℝ] V) (u : Column 3 U) : ⇑(mapColumn L u) =ᵐ[volume] fun x => L (u x) := L.coeFn_compLpL u

private def graphWithRows {U H : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (L : U →L[ℝ] H) (u : Column 3 U) (v : Column 3 H)
    (hv : L.compLpL 2 volume u=v) (dx : Fin 3 → Column 3 H) (weak : HasHilbertWeakGradientN v (fun i => dx i)) : energyGraph 3 L :=
  energyOf L u dx (by rw [hv]; exact weak)

variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
attribute [local instance] InnerProductSpace.complexToReal
variable (I : Q →L[ℂ] H) (inj : Function.Injective I) {Y : Set Phys} (mY : MeasurableSet Y)
    (B : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys)) (G : SecondTagDomainAt (I.restrictScalars ℝ) B)
local notation "J" => ContinuousLinearMap.comp (energyValue (n:=3) (I.restrictScalars ℝ)) G.toGraph.toContinuousLinearMap

def supportedToVarying : graph (embed I mY) →L[ℝ] G.Carrier :=
  G.toGraph.symm.toContinuousLinearMap.comp (supportedEnergyMap I mY inj)

theorem supportedToVarying_graph (w : graph (embed I mY)) :
    G.toGraph (supportedToVarying I inj mY B G w)=supportedEnergyMap I mY inj w := G.toGraph.apply_symm_apply _

theorem supportedToVarying_value (w : graph (embed I mY)) :
    J (supportedToVarying I inj mY B G w)=embed I mY w.val.fst := by
  change energyValue (I.restrictScalars ℝ) (G.toGraph _)=_
  rw [supportedToVarying_graph,supportedEnergyMap_value]

/-- On the outer x chart the physical kinetic projection agrees as an L²
class with the original second-site-gauged column. -/
theorem supportedColumn_kinetic (w : GraphColumn I mY) :
    (J).compLpL 2 volume (mapColumn (U:=graph (embed I mY)) (V:=G.Carrier) (supportedToVarying I inj mY B G) w)=graphColumnKinetic I inj mY w := by
  apply Lp.ext
  filter_upwards [(J).coeFn_compLpL (mapColumn (U:=graph (embed I mY)) (V:=G.Carrier) (supportedToVarying I inj mY B G) w),
    mapColumn_ae (U:=graph (embed I mY)) (V:=G.Carrier) (supportedToVarying I inj mY B G) w,graphColumnKinetic_ae I inj mY w] with x val row orig
  exact val.trans ((congrArg (fun q : G.Carrier => (J) q) row).trans ((supportedToVarying_value I inj mY B G _).trans orig.symm))

/-- The actual three first-tag derivatives produce the original mixed x graph
whose fibre is the full varying second-tag form. -/
def varyingColumnOfSupported (w : GraphColumn I mY) (dx : Fin 3 → Column 3 (Column 3 H))
    (weak : HasHilbertWeakGradient (graphColumnKinetic I inj mY w) (fun i => dx i)) :
    energyGraph (F:=G.Carrier) (H:=Column 3 H) 3 J :=
  graphWithRows (U:=G.Carrier) (H:=Column 3 H) J _ _ (supportedColumn_kinetic I inj mY B G w) dx
    (hasHilbertWeakGradientN_three_iff.mpr weak)

open private gradient_rowsOf from ThermalCrystals.Ground.LiftChartEnergy

theorem varyingColumnOfSupported_data (w : GraphColumn I mY) (dx : Fin 3 → Column 3 (Column 3 H))
    (weak : HasHilbertWeakGradient (graphColumnKinetic I inj mY w) (fun i => dx i)) :
    let W := varyingColumnOfSupported I inj mY B G w dx weak
    energyValue (F:=G.Carrier) (H:=Column 3 H) J W=graphColumnKinetic I inj mY w ∧
    (∀ i, energyGradient (F:=G.Carrier) (H:=Column 3 H) J i W=dx i) ∧
    ∀ᵐ x ∂volume, G.toGraph (energyTransverse (F:=G.Carrier) (H:=Column 3 H) J W x)=supportedEnergyMap I mY inj (lpValue (B:=graph (embed I mY)) w x) := by
  intro W
  refine ⟨supportedColumn_kinetic I inj mY B G w,fun i => gradient_rowsOf _ _ i,?_⟩
  have ev := mapColumn_ae (U:=graph (embed I mY)) (V:=G.Carrier) (supportedToVarying I inj mY B G) w
  exact ev.mono fun x e => (congrArg G.toGraph e).trans (supportedToVarying_graph I inj mY B G (lpValue (B:=graph (embed I mY)) w x))

end

end ThermalCrystals.Ground
