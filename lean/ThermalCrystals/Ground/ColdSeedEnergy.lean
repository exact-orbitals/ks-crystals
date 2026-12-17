import ThermalCrystals.Ground.ColdSeedColumn

/-! # One graph for each masked Y row

The seed already gives the value and first letters. The remaining
analytic input consists of the nine ordered pairs.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity
attribute [local instance] GraphTransport.graphInner

variable {m : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Every masked row through order two has an energy representative. -/
abbrev ReceiverEnergyRows (V : F →L[ℝ] H)
    (w : energyGraph 3 V) (dw : Fin 3 → energyGraph 3 V)
    (mask : Column 3 H → Column 3 H) : Prop :=
    ∀ v : List (Fin 3), v.length ≤ 2 →
      ∃ z : energyGraph 3 V, energyValue V z = mask (receiverRow V w dw v)

/-- Once the two fibre maps commute with evaluation, only the ordered
pairs need new representatives. State this before choosing the X fibre. -/
abbrev ReceiverEnergyStep (V : F →L[ℝ] H) (Y K : H →L[ℝ] H)
    (η : Cutoff 3) (X R : F →L[ℝ] F)
    (w : energyGraph 3 V) (dw : Fin 3 → energyGraph 3 V)
    (mask : Column 3 H → Column 3 H) : Prop :=
    ∀ (cx : V.comp X = Y.comp V), V.comp R = K.comp V →
    (∀ j k : Fin 3, ∃ z : energyGraph 3 V, energyValue V z =
      cutColumn η (K.compLpL 2 volume
        (energyGradient V j (transverseMask V X Y cx (dw k))))) →
    ReceiverEnergyRows V w dw mask

/-- The Y-outer graph carries a form column, the first X derivatives
and the first Y derivatives of the very column used in the observation. -/
def YEnergyRows (I : F →L[ℝ] H) (J : H →L[ℝ] H) (χ : Cutoff m) (η : Cutoff 3)
    {u : Column 3 (Column m H)} (s : YSeed I u) : Prop :=
  ReceiverEnergyRows (energyValue (n := m) I) s.root s.first (maskedReceiver J χ η)

/-- Identify the ambient mask before introducing either energy graph. -/
private theorem maskedReceiver_apply (J : H →L[ℝ] H) (χ : Cutoff m) (η : Cutoff 3)
    (r : Column 3 (Column m H)) :
    maskedReceiver J χ η r =
      cutColumn η ((J.compLpL 2 (volume : Measure (Space m))).compLpL 2 volume
        ((tagCutMap (H := H) χ).compLpL 2 volume r)) := rfl

/-- The same two fibre maps act on every word. Split the list and
compose the two maps before specializing the fibre to an X graph. -/
private theorem receiverEnergy (V : F →L[ℝ] H) (Y K : H →L[ℝ] H)
    (η : Cutoff 3) (X R : F →L[ℝ] F)
    (w : energyGraph 3 V) (dw : Fin 3 → energyGraph 3 V)
    (mask : Column 3 H → Column 3 H)
    (act : ∀ r, mask r = cutColumn η (K.compLpL 2 volume (Y.compLpL 2 volume r))) :
    ReceiverEnergyStep V Y K η X R w dw mask := by
  intro cx cr pair
  let applyK := fun r : Column 3 H => cutColumn η (K.compLpL 2 volume r)
  have lower (u : energyGraph 3 V) :
      ∃ z : energyGraph 3 V, energyValue V z = applyK (Y.compLpL 2 volume (energyValue V u)) := by
    let a := transverseMask V X Y cx u
    let b := transverseMask V R K cr a
    exact ⟨cutEnergy V η b, (cutEnergy_value V η b).trans
      ((congrArg (cutColumn η) (transverseMask_value V R K cr a)).trans
        (congrArg applyK (transverseMask_value V X Y cx u)))⟩
  intro v hv
  rw [act]
  match v with
  | [] => exact lower w
  | [k] => exact lower (dw k)
  | [j,k] =>
    obtain ⟨z, hz⟩ := pair j k
    exact ⟨z, hz.trans (congrArg applyK (transverseMask_gradient V X Y cx (dw k) j))⟩
  | _ :: _ :: _ :: _ => simp at hv

/-- Only the last row needs an estimate. The lower rows take the two
transverse maps directly. In particular the gate on a pair is the same
one used at the empty word. -/
theorem yEnergyRows (I : F →L[ℝ] H) (J : H →L[ℝ] H) (χ : Cutoff m) (η : Cutoff 3)
    {u : Column 3 (Column m H)} (s : YSeed I u)
    (X R : energyGraph m I →L[ℝ] energyGraph m I) :
    ReceiverEnergyStep (energyValue (n := m) I) (tagCutMap (H := H) χ)
      (J.compLpL 2 (volume : Measure (Space m))) η X R s.root s.first
      (maskedReceiver J χ η) :=
  receiverEnergy (F := energyGraph m I) (H := Column m H)
    (energyValue (n := m) I) (tagCutMap (H := H) χ)
    (J.compLpL 2 (volume : Measure (Space m))) η X R s.root s.first
    (maskedReceiver J χ η) (maskedReceiver_apply J χ η)

end ThermalCrystals.Ground.ColdGain
