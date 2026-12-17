import ThermalCrystals.Ground.LiftSignedTensor
import ThermalCrystals.Ground.LiftGraphTransport

/-! # The local implication from a first receiver law to a pair state -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace ThermalCrystals.Ground.LiftRegularity
attribute [local instance] GraphTransport.graphInner
variable {m : ℕ} {Q H : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- This is a consequence of the [k] equation, with the derivative
of the spatial cutoff retained in the observed value. -/
def M1SeedAt (I : Q →L[ℝ] H) (inj : Function.Injective I)
    (A : Q →L[ℝ] Q) (J : H →L[ℝ] H) (cmp : I.comp A = J.comp I)
    (B C : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys)) (Ω : Set Phys)
    (ξ : Cutoff 3) (j k : Fin 3) : Prop :=
  let V := energyValue (n := m) I
  let P := energyTransverse (n := m) I
  let T := energyMaskMap (m := m) I inj A J cmp
  let K := J.compLpL 2 (volume : Measure (Space m))
  let c : V.comp T = K.comp V := ContinuousLinearMap.ext fun z => transverseMask_value I A J cmp z
  let val : energyGraph 3 V →L[ℝ] Column 3 (Column m H) := energyValue V
  let grad (i : Fin 3) : energyGraph 3 V →L[ℝ] Column 3 (Column m H) := energyGradient V i
  ∀ (w : energyGraph 3 V) (dw : Fin 3 → energyGraph 3 V),
    (∀ i, val (dw i) = grad i w) →
  ∀ G : Column 3 (Column m H),
    let u := (P.comp T).compLpL 2 volume (energyTransverse (n := 3) V w)
    (∀ t : energyGraph 3 V, InteriorEnergyTest V Ω t →
      let θ := transverseMask V T K c t
      secondTagVaryingPair V (receiverSeedXField P B) (dw k) (transverseMask V T K c θ) =
        inner ℝ G (energyValue (n := 3) V θ) - inner ℝ (m1StepFlux P C u) (energyTransverse (n := 3) V θ)) →
    ∃ z : energyGraph 3 V, energyValue (n := 3) V z =
      K.compLpL 2 volume (energyGradient (n := 3) V j (cutEnergy V ξ (dw k)))

end ThermalCrystals.Ground.LiftRegularity
