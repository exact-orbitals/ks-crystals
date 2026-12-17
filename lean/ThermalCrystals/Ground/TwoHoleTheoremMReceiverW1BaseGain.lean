import ThermalCrystals.Ground.LiftGraphCut
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Base
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1BaseCut
import ThermalCrystals.Ground.TwoHoleLiftStatements

/-! # The X-outer [j,k] graph from the graded source and the lower physical law -/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped InnerProductSpace ENNReal

namespace ThermalCrystals.Ground.LiftRegularity
attribute [local instance] GraphTransport.graphInner

variable {m : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The zeroth tensor and the matching first graph rows are on the
same padded chart. X is cut before the two receiver steps. The chart
dimension `m` and the jet order `p` are free. -/
def M1BaseGain (p : ℕ) (hm : 2 < m) (I : F →L[ℝ] H) (inj : Function.Injective I)
    (A : F →L[ℝ] F) (J : H →L[ℝ] H) (cmp : I.comp A = J.comp I)
    (B : Lp (F →L[ℝ] F) ∞ (volume : Measure Phys))
    (T : SecondTagFormDomain (energyGraph 3 I) (secondTagVaryingPair I B))
    (Ω : Set Phys) (κ ζ c : ℝ) (χ : Cutoff m) (η : Cutoff 3) (j k : Fin 3) : Prop :=
  let V := energyValue (n := m) I
  let R := energyMaskMap (m := m) I inj A J cmp
  let K := J.compLpL 2 (volume : Measure (Space m))
  let P := energyTransverse (n := m) I
  let X := tagCutEnergyMap I inj χ
  let Y := tagCutMap (H := H) χ
  let cx : V.comp X = Y.comp V := ContinuousLinearMap.ext fun v => cutEnergy_value I χ v
  let cut := transverseMask (n := 3) V X Y cx
  let L := (energyValue I).comp T.toGraph.toContinuousLinearMap
  ∀ (w : energyGraph 3 V) (dw : Fin 3 → energyGraph 3 V),
    (∀ t, energyValue V (dw t) = energyGradient V t w) →
  ∀ U : List (Fin m) → List (Fin 3) → Space m × Phys → H,
    IsMixedSobolevJet p 2 U →
    ReceiverTopOnceTensor V (receiverSeedXField P B) R Ω (cut w)
      (m1CutRhs I hm κ ζ c χ K (energyTransverse V w) (cut w) (U [] [])) →
    ∃ (v : energyGraph m L) (f : Space m × Phys → H), MemLp f 2 volume ∧
      energyValue L v = topZeroSlices f ∧
      cutColumn η (K.compLpL 2 volume (Y.compLpL 2 volume (energyGradient V j (dw k)))) =
        topZeroOuter f

/-- The X cutoff of the graph and the X cutoff of its values are the same map. -/
private theorem m1_cut_value (I : F →L[ℝ] H) (inj : Function.Injective I) (χ : Cutoff m) :
    (energyValue (n := m) I).comp (tagCutEnergyMap I inj χ) =
      (tagCutMap (H := H) χ).comp (energyValue (n := m) I) :=
  ContinuousLinearMap.ext fun v => cutEnergy_value I χ v

set_option maxHeartbeats 600000 in
/-- The signed first tensor of the cut graph gives the gain. Every map is written out, so
the proof context holds no local definition. -/
theorem m1_graded_gain {p : ℕ} (hm : 2 < m)
    (I : F →L[ℝ] H) (inj : Function.Injective I) (A : F →L[ℝ] F)
    (J : H →L[ℝ] H) (cmp : I.comp A = J.comp I) (sym : J.toLinearMap.IsSymmetric)
    (B C : Lp (F →L[ℝ] F) ∞ (volume : Measure Phys))
    (T : SecondTagFormDomain (energyGraph 3 I) (secondTagVaryingPair I B))
    {Ω : Set Phys} (ho : IsOpen Ω) (κ ζ c : ℝ) (χ : Cutoff m) (ξ η : Cutoff 3)
    {O : Set Phys} (hO : IsOpen O) (inside : tsupport (⇑η) ⊆ O) (flat : ∀ y ∈ O, ξ y = 1)
    (j k : Fin 3) (seed : M1SeedAt (m := m) I inj A J cmp B C Ω ξ j k)
    (first : ∀ (w : energyGraph 3 (energyValue (n := m) I))
        (dw : Fin 3 → energyGraph 3 (energyValue (n := m) I)),
      (∀ i, energyValue (energyValue (n := m) I) (dw i) =
        energyGradient (energyValue (n := m) I) i w) →
      ∀ (G : Column 3 (Column m H)) (dG : Fin 3 → Column 3 (Column m H)),
        HasHilbertWeakGradientN G (fun i => dG i) →
        ReceiverTopOnceTensor (energyValue (n := m) I)
          (receiverSeedXField (energyTransverse (n := m) I) B)
          (energyMaskMap (m := m) I inj A J cmp) Ω w G →
        M1FirstTensor (energyValue (n := m) I)
          (receiverSeedXField (energyTransverse (n := m) I) B)
          (energyMaskMap (m := m) I inj A J cmp) Ω (dw k) (dG k)
          (m1StepFlux (energyTransverse (n := m) I) C
            (((energyTransverse (n := m) I).comp (energyMaskMap (m := m) I inj A J cmp)).compLpL 2
              volume (energyTransverse (energyValue (n := m) I) w)))) :
    M1BaseGain p hm I inj A J cmp B T Ω κ ζ c χ η j k := by
  refine fun w dw read U jet base => ?_
  have hv : Function.Injective (energyValue (n := m) I) := energyValue_injective I inj
  have pre := (physical_derivative_rows (energyValue (n := m) I) hv w dw read).1
  have step (i : Fin 3) : energyValue (energyValue (n := m) I)
      (transverseMask (n := 3) (energyValue (n := m) I) (tagCutEnergyMap I inj χ)
        (tagCutMap (H := H) χ) (m1_cut_value I inj χ) (dw i)) =
      (tagCutMap (H := H) χ).compLpL 2 volume (energyGradient (energyValue (n := m) I) i w) :=
    (transverseMask_value (energyValue (n := m) I) (tagCutEnergyMap I inj χ)
      (tagCutMap (H := H) χ) (m1_cut_value I inj χ) (dw i)).trans
      (congrArg ((tagCutMap (H := H) χ).compLpL 2 volume) (read i))
  have hit (i : Fin 3) : energyValue (energyValue (n := m) I)
      (transverseMask (n := 3) (energyValue (n := m) I) (tagCutEnergyMap I inj χ)
        (tagCutMap (H := H) χ) (m1_cut_value I inj χ) (dw i)) =
      energyGradient (energyValue (n := m) I) i
        (transverseMask (n := 3) (energyValue (n := m) I) (tagCutEnergyMap I inj χ)
          (tagCutMap (H := H) χ) (m1_cut_value I inj χ) w) :=
    (step i).trans (transverseMask_gradient (energyValue (n := m) I) (tagCutEnergyMap I inj χ)
      (tagCutMap (H := H) χ) (m1_cut_value I inj χ) w i).symm
  have weak := m1_cut_source_weak I hm κ ζ c χ (J.compLpL 2 (volume : Measure (Space m)))
    (energyTransverse (energyValue (n := m) I) w)
    (fun i => energyTransverse (energyValue (n := m) I) (dw i)) pre
    (transverseMask (n := 3) (energyValue (n := m) I) (tagCutEnergyMap I inj χ)
      (tagCutMap (H := H) χ) (m1_cut_value I inj χ) w)
    (fun i => transverseMask (n := 3) (energyValue (n := m) I) (tagCutEnergyMap I inj χ)
      (tagCutMap (H := H) χ) (m1_cut_value I inj χ) (dw i)) hit jet
  have signed := first _ _ hit _ _ weak base
  have lift := m1_seed_tensor_lift I inj A J cmp sym B C T ho ξ η hO inside flat
    j k seed (tagCutEnergyMap I inj χ) (tagCutMap (H := H) χ) (m1_cut_value I inj χ) w _ step _
    signed
  have e : energyGradient (energyValue (n := m) I) j
      (transverseMask (n := 3) (energyValue (n := m) I) (tagCutEnergyMap I inj χ)
        (tagCutMap (H := H) χ) (m1_cut_value I inj χ) (dw k)) =
      (tagCutMap (H := H) χ).compLpL 2 volume (energyGradient (energyValue (n := m) I) j (dw k)) :=
    transverseMask_gradient (energyValue (n := m) I) (tagCutEnergyMap I inj χ)
      (tagCutMap (H := H) χ) (m1_cut_value I inj χ) (dw k) j
  refine lift.elim fun v hv' => hv'.elim fun f hf => ⟨v, f, hf.1, hf.2.1, ?_⟩
  exact (congrArg (fun t => cutColumn η
    ((J.compLpL 2 (volume : Measure (Space m))).compLpL 2 volume t)) e).symm.trans hf.2.2

end ThermalCrystals.Ground.LiftRegularity
