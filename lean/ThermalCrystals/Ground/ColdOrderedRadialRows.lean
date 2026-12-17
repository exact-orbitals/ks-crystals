import ThermalCrystals.Ground.ColdOrderedCut
import ThermalCrystals.Ground.ColdPairBounds
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Kinetic
import ThermalCrystals.Ground.LiftRowOrder

/-! # Ordered X derivatives of the measured Y drift

The kinetic witnesses used to read a letter also pay for the Hardy term.
At the root only a bounded multiplier on each measured first row enters.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity
attribute [local instance] GraphTransport.graphInner

variable {n p : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "Word" => List (Fin n)
local notation "Joint" => Column n (Column 3 H)
local notation "IdH" => ContinuousLinearMap.id ℝ H

private theorem radialCutSum (χ : Cutoff n) (η : Cutoff 3)
    (u : Fin 3 → Joint) (a : Fin 3 → Word → ℝ)
    (rows : ∀ t, TopZeroHasRows (p+1) (u t) (a t)) :
    TopZeroHasRows p (cutColumn χ ((tagCutMap η).compLpL 2 volume (∑ t, u t)))
      (orderedCutCost p χ (fun v => ∑ t, cutoffSize η * a t v)) := by
  apply orderedCutRows
  rw [map_sum]
  refine topZero_rows_sum _ (fun t v => cutoffSize η * a t v) ?_
  exact fun t => (m1_cut_rows η (rows t)).mono_order (Nat.le_succ p)

variable (χ ξ : Cutoff n) (η : Cutoff 3) (ζ : ℝ)

/-- Keep the estimate before the adjoint in the drift split. Both reads
for orderedLetterRadial refer to the very graphs in the sum. -/
theorem orderedLetterRadialRows (k : Fin 3)
    {U : List (Fin n) → List (Fin 3) → Space n × Phys → H} {C : ℝ}
    (jet : IsMixedSobolevJet (p+1) 2 U)
    (cap : mixedJetNormSq U (p+1) 2 ≤ C^2) :
    ∃ g : Fin 3 → Column n (energyGraph 3 IdH),
      (∀ t, (energyValue (n := 3) IdH).compLpL 2 (volume : Measure (Space n)) (g t) =
        cutColumn ξ (topZeroSlices (U [] [t]))) ∧
      (∀ t i, (energyGradient (n := 3) IdH i).compLpL 2 (volume : Measure (Space n)) (g t) =
        cutColumn ξ (topZeroSlices (U [] [i,t]))) ∧
      TopZeroHasRows p (cutColumn χ ((tagCutMap η).compLpL 2 volume
        (pairDriftColumn ζ k g)))
        (orderedCutCost p χ (pairDriftCost ξ η ζ C k)) := by
  let data := fun t => m1_kinetic_drift_input ξ t jet cap
  let g := fun t => (data t).choose
  refine ⟨g, fun t => (data t).choose_spec.2.1, fun t => (data t).choose_spec.2.2, ?_⟩
  refine radialCutSum (p := p) χ η (fun t => (m1DriftStep IdH ζ t k).compLpL 2 volume (g t))
    (fun t v => m1DriftCost ζ t k * m1KineticCost ξ C v) ?_
  intro t
  exact topZero_rows_fiber (m1DriftStep IdH ζ t k) (m1_drift_cost IdH ζ t k)
    (data t).choose_spec.1

def rootRadialCost (ξ : Cutoff n) (η : Cutoff 3) (ζ C : ℝ) (v : Word) : ℝ :=
  ∑ t : Fin 3, cutoffSize η * (liftDriftConstant ζ t [] * (topZeroCutCost ξ v * |C|))

/-- No graph reconstruction is needed for orderedRootRadial. -/
theorem orderedRootRadialRows
    {U : List (Fin n) → List (Fin 3) → Space n × Phys → H} {C : ℝ}
    (jet : IsMixedSobolevJet (p+1) 2 U)
    (cap : mixedJetNormSq U (p+1) 2 ≤ C^2) :
    TopZeroHasRows p (cutColumn χ ((tagCutMap η).compLpL 2 volume
      (∑ t, (secondTagDriftMap (H := H) ζ t []).compLpL 2 (volume : Measure (Space n))
        (cutColumn ξ (topZeroSlices (U [] [t]))))))
      (orderedCutCost p χ (rootRadialCost ξ η ζ C)) := by
  refine radialCutSum (p := p) χ η (fun t => (secondTagDriftMap (H := H) ζ t []).compLpL 2 (volume : Measure (Space n))
    (cutColumn ξ (topZeroSlices (U [] [t]))))
    (fun t v => liftDriftConstant ζ t [] * (topZeroCutCost ξ v * |C|)) ?_
  intro t
  exact topZero_rows_fiber _ (secondTagDriftMap_norm (H := H) ζ t [])
    (x_cut_rows ξ jet [t] (by simp) cap)

end ThermalCrystals.Ground.ColdGain
