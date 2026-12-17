import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1StepFlux
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverSeedChart
import ThermalCrystals.Ground.LiftPhysicalDerivativeRows

/-! # Localize the signed [k] equation and read its actual lower flux -/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal Topology

namespace ThermalCrystals.Ground.LiftRegularity
open private receiver_form_action_cut from ThermalCrystals.Ground.TwoHoleTheoremMReceiverSeedChart

variable {m : ℕ} {X H Q : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]

/-- Read the derivative of the once-weighted spectator form from the
matched first rows. This derivative is taken before inserting B₁. -/
theorem m1_step_flux_input (V : X →L[ℝ] H) (inj : Function.Injective V)
    (P : X →L[ℝ] Column m Q) (A : X →L[ℝ] X) (ξ : Cutoff 3)
    (w : energyGraph 3 V) (dw : Fin 3 → energyGraph 3 V)
    (read : ∀ i, energyValue V (dw i) = energyGradient V i w) :
    let U := fun z : energyGraph 3 V => (P.comp A).compLpL 2 volume (energyTransverse V z)
    let u := cutColumn ξ (U w)
    (∀ᵐ y ∂volume, y ∉ tsupport (⇑ξ) → u y = 0) ∧
      HasHilbertWeakGradientN u
        (fun i => (cutColumn (cutDeriv i ξ) (U w) + cutColumn ξ (U (dw i)) : Column 3 (Column m Q))) := by
  intro U u
  constructor
  · filter_upwards [cutColumn_ae ξ (U w)] with y hy
    intro out
    exact hy.trans (by rw [image_eq_zero_of_notMem_tsupport out, zero_smul])
  · have weak := (physical_derivative_rows V inj w dw read).1
    exact cutColumn_gradient ξ (U w) (fun i => U (dw i))
      (weakGradient_fiber (P.comp A) _ (fun i => energyTransverse V (dw i)) weak)

/-- Move ξ from the complete test to the signed source without a second
spectator multiplier. The correction to G uses the matched [k] graph. -/
theorem m1_step_localize (V : X →L[ℝ] H) (P : X →L[ℝ] Column m Q)
    (A : X →L[ℝ] X) (K : H →L[ℝ] H)
    (cmp : V.comp A = K.comp V) (sym : K.toLinearMap.IsSymmetric)
    (B : Lp (X →L[ℝ] X) ∞ (volume : Measure Phys))
    (C : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys))
    (ξ : Cutoff 3) {Ω : Set Phys} (inside : tsupport (⇑ξ) ⊆ Ω)
    (w : energyGraph 3 V) (G : Column 3 H) (u : Column 3 (Column m Q))
    (law : ∀ t : energyGraph 3 V, InteriorEnergyTest V Ω t →
      let θ := transverseMask V A K cmp t
      secondTagVaryingPair V B w (transverseMask V A K cmp θ) =
        inner ℝ G (energyValue V θ) - inner ℝ (m1StepFlux P C u) (energyTransverse V θ))
    (t : energyGraph 3 V) :
    let θ := transverseMask V A K cmp t
    secondTagVaryingPair V B (cutEnergy V ξ w) (transverseMask V A K cmp θ) =
      inner ℝ (cutColumn ξ G - K.compLpL 2 volume (chartError V ξ w)) (energyValue V θ) -
      inner ℝ (m1StepFlux P C (cutColumn ξ u)) (energyTransverse V θ) := by
  intro θ
  have h := law (cutEnergy V ξ t) (cutEnergy_interior V Ω ξ inside t)
  dsimp only at h
  rw [transverseMask_cutEnergy, transverseMask_cutEnergy, cutEnergy_value, cutEnergy_transverse] at h
  change secondTagVaryingPair V B w (cutEnergy V ξ (transverseMask V A K cmp θ)) =
    inner ℝ G (cutColumn ξ (energyValue V θ)) -
      inner ℝ (m1StepFlux P C u) (cutColumn ξ (energyTransverse V θ)) at h
  have eq : m1StepFlux P C (cutColumn ξ u) = cutColumn ξ (m1StepFlux P C u) := by
    unfold m1StepFlux
    rw [receiver_form_action_cut, cutColumn_compLp]
  let v := energyValue V θ
  let z := energyTransverse V θ
  let g := chartError V ξ w
  let f := m1StepFlux P C u
  let fξ := m1StepFlux P C (cutColumn ξ u)
  let kg := K.compLpL 2 volume g
  have eG : inner ℝ G (cutColumn ξ v) = inner ℝ (cutColumn ξ G) v :=
    (cutColumn_symmetric ξ G v).symm
  have eF : inner ℝ f (cutColumn ξ z) = inner ℝ fξ z :=
    (cutColumn_symmetric ξ f z).symm.trans (congrArg (fun q : Column 3 X => inner ℝ q z) eq.symm)
  have eK : inner ℝ g (energyValue V (transverseMask V A K cmp θ)) = inner ℝ kg v :=
    (congrArg (inner ℝ g) (transverseMask_value V A K cmp θ)).trans
      (symmetric_column_pair K sym g v).symm
  calc
    _ = secondTagVaryingPair V B w (cutEnergy V ξ (transverseMask V A K cmp θ)) -
        inner ℝ g (energyValue V (transverseMask V A K cmp θ)) :=
      receiver_varyingPair_cut V B ξ w (transverseMask V A K cmp θ)
    _ = (inner ℝ (cutColumn ξ G) v - inner ℝ fξ z) - inner ℝ kg v :=
      congrArg₂ (fun a b : ℝ => a - b) (h.trans (congrArg₂ (fun a b : ℝ => a - b) eG eF)) eK
    _ = (inner ℝ (cutColumn ξ G) v - inner ℝ kg v) - inner ℝ fξ z := by ring
    _ = inner ℝ (cutColumn ξ G - kg) v - inner ℝ fξ z :=
      congrArg (fun a : ℝ => a - inner ℝ fξ z) (inner_sub_left _ _ _).symm

end ThermalCrystals.Ground.LiftRegularity
