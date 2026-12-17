import ThermalCrystals.Ground.LiftSignedTensor
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroOnceTensor
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1StepPhysical
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1StepTranspose
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverSeedPlateau

/-! # From signed first-order scalar tests to the X-outer second receiver graph -/

noncomputable section
open MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace ContDiff ENNReal

namespace ThermalCrystals.Ground.LiftRegularity
local instance stepTensorGraphInner {D E : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [CompleteSpace D] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (n : ℕ) (I : D →L[ℝ] E) : InnerProductSpace ℝ (energyGraph n I) :=
  Submodule.innerProductSpace (energyGraph n I)

variable {n m : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1450000 in
/-- The x-outer input to the ordered gain, also read on the receiver
plateau. The earlier seed outputs need only match after their own
gate. Neither orientation of the new graph is assumed. -/
theorem m1_seed_tensor_lift (I : F →L[ℝ] H) (inj : Function.Injective I)
    (A : F →L[ℝ] F) (J : H →L[ℝ] H) (cmp : I.comp A = J.comp I) (sym : J.toLinearMap.IsSymmetric)
    (B C : Lp (F →L[ℝ] F) ∞ (volume : Measure Phys))
    (T : SecondTagFormDomain (energyGraph 3 I) (secondTagVaryingPair I B))
    {Ω : Set Phys} (ho : IsOpen Ω) (ξ η : Cutoff 3) {O : Set Phys} (hO : IsOpen O)
    (inside : tsupport (⇑η) ⊆ O) (flat : ∀ y ∈ O, ξ y = 1) (j k : Fin 3)
    (seed : M1SeedAt (m := m) I inj A J cmp B C Ω ξ j k) :
    let V := energyValue (n := m) I
    let P := energyTransverse (n := m) I
    let R := energyMaskMap (m := m) I inj A J cmp
    let K := J.compLpL 2 (volume : Measure (Space m))
    let L := (energyValue (n := 3) I).comp T.toGraph.toContinuousLinearMap
    ∀ (A₀ : energyGraph m I →L[ℝ] energyGraph m I) (K₀ : Column m H →L[ℝ] Column m H)
      (c₀ : V.comp A₀ = K₀.comp V) (w₀ : energyGraph 3 V) (dw : Fin 3 → energyGraph 3 V),
      (∀ i, energyValue (n := 3) V (dw i) = K₀.compLpL 2 volume (energyGradient (n := 3) V i w₀)) →
    ∀ G : Column 3 (Column m H),
      let w := transverseMask V A₀ K₀ c₀ w₀
      let u := (P.comp R).compLpL 2 volume (energyTransverse (n := 3) V w)
      M1FirstTensor V (receiverSeedXField P B) R Ω (dw k) G (m1StepFlux P C u) →
    ∃ (v : energyGraph m L) (f : Space m × Phys → H), MemLp f 2 volume ∧
      energyValue (n := m) L v = topZeroSlices f ∧
      cutColumn η (K.compLpL 2 volume (energyGradient (n := 3) V j (dw k))) = topZeroOuter f := by
  intro V P R K L A₀ K₀ c₀ w₀ dw read G w u law
  have match0 (i : Fin 3) : energyValue (n := 3) V (dw i) = energyGradient (n := 3) V i w :=
    (read i).trans (transverseMask_gradient V A₀ K₀ c₀ w₀ i).symm
  have c : V.comp R = K.comp V := ContinuousLinearMap.ext fun z => transverseMask_value I A J cmp z
  have tensor := m1_first_tensor_extend V (energyValue_injective I inj) (receiverSeedXField P B)
    R K c (symmetric_column_pair J sym) ho (dw k) G (m1StepFlux P C u) law
  have seeded := seed w dw match0 G tensor
  let z : energyGraph 3 V := seeded.choose
  have hz := seeded.choose_spec
  have plate := receiver_seed_plateau_carrier (n := 3) V K ξ η O hO inside flat j (dw k) z hz
  have transposed := m1_step_transpose_of_types (m := m) I B T (cutEnergy V η z)
  let v : energyGraph m L := transposed.choose
  let f : Space m × Phys → H := transposed.choose_spec.choose
  have body := transposed.choose_spec.choose_spec
  exact ⟨v,f,body.1,body.2.2,plate.symm.trans body.2.1⟩

end ThermalCrystals.Ground.LiftRegularity
