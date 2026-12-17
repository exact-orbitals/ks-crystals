import ThermalCrystals.Ground.LiftWeightedIMS
import ThermalCrystals.Ground.LiftSecondTagForm
import ThermalCrystals.Ground.LiftChartCutoff
import ThermalCrystals.Ground.LiftReceiverStep
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverSeedPlateau

/-! # The masked pair in Y order

The signed equation for the first letter is tested on a padded chart.
Its finite differences recover an energy vector for the derivative of the
cut first row. On the smaller plateau this is the derivative of the first
row itself. Neither a second X derivative nor a bound uniform in the cell
is needed here.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity
attribute [local instance] GraphTransport.graphInner

variable {m : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

open scoped InnerProductSpace in
/-- Extend the tensor identity and restrict the recovered derivative while
the form carrier is abstract. The lower flux is a fixed column here. -/
private theorem pairAt (V : F →L[ℝ] H) (inj : Function.Injective V)
    (R : F →L[ℝ] F) (K : H →L[ℝ] H) (cr : V.comp R = K.comp V)
    (sym : K.toLinearMap.IsSymmetric)
    (B : Lp (F →L[ℝ] F) ∞ (volume : Measure Phys))
    {Ω : Set Phys} (ho : IsOpen Ω) (ξ η : Cutoff 3) {O : Set Phys}
    (hO : IsOpen O) (inside : tsupport (⇑η) ⊆ O) (flat : ∀ y ∈ O, ξ y = 1)
    (j : Fin 3) (u : energyGraph 3 V) (G : Column 3 H) (S : Column 3 F)
    (signed : M1FirstTensor V B R Ω u G S)
    (recover :
      (∀ t : energyGraph 3 V, InteriorEnergyTest V Ω t →
        let θ := transverseMask V R K cr t
        secondTagVaryingPair V B u (transverseMask V R K cr θ) =
          inner ℝ G (energyValue V θ) - inner ℝ S (energyTransverse V θ)) →
      ∃ z : energyGraph 3 V, energyValue V z =
        K.compLpL 2 volume (energyGradient V j (cutEnergy V ξ u))) :
    ∃ z : energyGraph 3 V, energyValue V z =
      cutColumn η (K.compLpL 2 volume (energyGradient V j u)) := by
  obtain ⟨z, hz⟩ := recover (m1_first_tensor_extend V inj B R K cr sym ho u G S signed)
  exact ⟨cutEnergy V η z, receiver_seed_plateau_carrier V K ξ η O hO inside flat j u z hz⟩

/-- Recover an ordered pair from the signed k equation. The differentiated
coefficient acts on the once-masked root before taking differences in j.
The estimate applies to the k row and charges only lower rows. -/
theorem pairOfSigned (I : F →L[ℝ] H) (inj : Function.Injective I)
    (A : F →L[ℝ] F) (J : H →L[ℝ] H) (cmp : I.comp A = J.comp I)
    (sym : J.toLinearMap.IsSymmetric)
    (B C : Lp (F →L[ℝ] F) ∞ (volume : Measure Phys))
    {Ω : Set Phys} (ho : IsOpen Ω) (ξ η : Cutoff 3) {O : Set Phys}
    (hO : IsOpen O) (inside : tsupport (⇑η) ⊆ O) (flat : ∀ y ∈ O, ξ y = 1)
    (j k : Fin 3) (step : M1SeedAt (m := m) I inj A J cmp B C Ω ξ j k) :
    let V := energyValue (n := m) I
    let R := energyMaskMap (m := m) I inj A J cmp
    let K := J.compLpL 2 (volume : Measure (Space m))
    let P := energyTransverse (n := m) I
    ∀ (w : energyGraph 3 V) (dw : Fin 3 → energyGraph 3 V),
      (∀ i, energyValue V (dw i) = energyGradient V i w) →
    ∀ G : Column 3 (Column m H),
      M1FirstTensor V (receiverSeedXField P B) R Ω (dw k) G
        (m1StepFlux P C ((P.comp R).compLpL 2 volume (energyTransverse V w))) →
      ∃ z : energyGraph 3 V, energyValue V z =
        cutColumn η (K.compLpL 2 volume (energyGradient V j (dw k))) := by
  intro V R K P w dw read G signed
  have cr : V.comp R = K.comp V :=
    ContinuousLinearMap.ext fun z => transverseMask_value I A J cmp z
  exact pairAt V (energyValue_injective (m := m) I inj) R K cr
    (symmetric_column_pair (n := m) J sym) (receiverSeedXField P B) ho ξ η hO inside flat
    j (dw k) G (m1StepFlux P C ((P.comp R).compLpL 2 volume (energyTransverse V w)))
    signed (step w dw read G)

end ThermalCrystals.Ground.ColdGain
