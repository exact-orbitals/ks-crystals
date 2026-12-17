import ThermalCrystals.Ground.ColdLetterFlux
import ThermalCrystals.Ground.ColdLowerForm
import ThermalCrystals.Ground.ColdSeedColumn
import ThermalCrystals.Ground.LiftColumnFactor
import ThermalCrystals.Ground.LiftGraphCut

/-! # Identify the weighted form input to a first-letter flux

The masked Y equation and the X estimate use different representatives
and different orders of integration. Their values agree after applying
the form evaluation in both orders.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace ENNReal

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity
attribute [local instance] GraphTransport.graphInner

variable {n : ℕ} {Q H : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

variable (I : Q →L[ℝ] H)
local notation "L" => I.compLpL 2 (volume : Measure Phys)
local notation "Lx" => I.compLpL 2 (volume : Measure (Space n))

/-- Applying the form evaluation commutes with changing the outer variable. -/
private theorem mapInXOrder (u : Column 3 (Column n Q)) :
    (L).compLpL 2 volume (SliceTransport.inXOrder u) =
      SliceTransport.inXOrder ((Lx).compLpL 2 volume u) := by
  have joint := (SliceTransport.inXOrder_spec u).choose_spec
  have mf := joint.1
  have y := (congrArg ((Lx).compLpL 2 (volume : Measure Phys)) joint.2.1).trans
    (SliceTransport.map_outer I mf)
  have x := (congrArg ((L).compLpL 2 (volume : Measure (Space n))) joint.2.2).trans
    (SliceTransport.map_slices I mf)
  exact x.trans (SliceTransport.inXOrder_eq (I.comp_memLp' mf) y).symm

/-- Observe a transposed form column through the ambient gate. -/
theorem letterRootValue (C : Q →L[ℝ] Q) (O : Column 3 H →L[ℝ] Column 3 H)
    (lift : (L).comp (C.compLpL 2 volume) = O.comp L)
    (η : Cutoff 3) (q : Column 3 (Column n Q)) :
    (L).compLpL 2 volume (letterRoot C η q) =
      O.compLpL 2 volume (SliceTransport.inXOrder ((Lx).compLpL 2 volume (cutColumn η q))) := by
  let u := cutColumn η q
  have gate := ColumnTransport.intertwine (n := n) L (C.compLpL 2 (volume : Measure Phys))
    O lift (SliceTransport.inXOrder u)
  exact gate.symm.trans (congrArg (O.compLpL 2 (volume : Measure (Space n))) (mapInXOrder I u))

/-- Evaluate the wide-masked form column before the change of order.
The result is exactly the empty receiver row used by the X state. -/
theorem letterInputValue (inj : Function.Injective I)
    (A : Q →L[ℝ] Q) (J : H →L[ℝ] H) (cmp : I.comp A = J.comp I)
    (ξ : Cutoff n) (η : Cutoff 3) {f : Column 3 (Column n H)} (s : YSeed I f) :
    let V := energyValue (n := n) I
    let N := energyTransverse (n := n) I
    let G := energyMaskMap (m := n) I inj A J cmp
    let X := tagCutEnergyMap I inj ξ
    let Y := tagCutMap (H := H) ξ
    let cx : V.comp X = Y.comp V := ContinuousLinearMap.ext fun z => cutEnergy_value I ξ z
    let v := transverseMask V X Y cx s.root
    let q := (N.comp G).compLpL 2 volume (energyTransverse V v)
    SliceTransport.inXOrder ((Lx).compLpL 2 volume (cutColumn η q)) = seedColumn I J ξ η s [] := by
  intro V N G X Y cx v q
  let K := J.compLpL 2 (volume : Measure (Space n))
  have act (z : energyGraph n I) : ((Lx).comp (N.comp G)) z = K (V z) :=
    transverseMask_value I A J cmp z
  have val : (Lx).compLpL 2 volume q = K.compLpL 2 volume (energyValue V v) :=
    (fiber_comp (N.comp G) Lx (energyTransverse V v)).trans
      (ColumnTransport.factor V K ((Lx).comp (N.comp G)) act (energyTransverse V v))
  -- Evaluate through the Y cutoff, then identify the X cut on the root.
  have root := transverseMask_value V X Y cx s.root
  have measured := val.trans (congrArg (K.compLpL 2 (volume : Measure Phys)) root)
  have cut := (cutColumn_compLp Lx η q).trans (congrArg (cutColumn η) measured)
  exact congrArg (SliceTransport.inXOrder (m := 3) (n := n) (H := H)) cut

end ThermalCrystals.Ground.ColdGain
