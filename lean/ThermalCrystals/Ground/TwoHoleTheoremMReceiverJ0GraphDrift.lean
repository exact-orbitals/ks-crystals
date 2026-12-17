import ThermalCrystals.Ground.TwoHoleTheoremMReceiverJ0BoxDrift
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1EmptyTowerSource

/-! # Critical X forcing on an observed graph -/

noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped BoundedContinuousFunction
namespace ThermalCrystals.Ground.LiftRegularity
open private tower_mask_drift from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1EmptyTowerSource

variable {d : ℕ} {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "N" => 2*d+3

def m2ReceiverXCost (χ : Cutoff N) (ω : Cutoff 3) (κ C : ℝ) (a : List (Fin N)) : ℝ :=
  topZeroCutCost χ a * topZeroDriftBudget N (d+2) κ
    (topZeroWordSum (d+3) (fun _ : List (Fin N) => ‖(ω : Phys →ᵇ ℝ)‖ * |C|))

set_option maxHeartbeats 850000 in
/-- Y is the graph action at the relevant stage. It can be the
receiver cutoff on an already masked graph or the mask itself on
a receiver-cut graph. Only the kinetic observation K is priced. -/
theorem m2_receiver_graph_drift (hn : 2 < N) (κ : ℝ) (χ : Cutoff N) (ω : Cutoff 3)
    {X : List (Fin N) → List (Fin 3) → Space N × Phys → H}
    (jet : IsMixedSobolevJet (d+3) 2 X)
    {C : ℝ} (cap : mixedJetNormSq X (d+3) 2 ≤ C^2)
    (rad : ∃ t : ℝ × Phys → H, ∀ᵐ z ∂(volume : Measure (Space N × Phys)),
      X [] [] z = t (‖z.1‖,z.2))
    (y : List (Fin 3)) (hy : y.length ≤ 2)
    (K : Column 3 H →L[ℝ] Column 3 H) (nk : ‖K‖ ≤ 1)
    (J : E →L[ℝ] Column 3 H) (A : E →L[ℝ] E) (Y : Column 3 H →L[ℝ] Column 3 H)
    (cmp : J.comp A = Y.comp J) (w : energyGraph N J)
    (hit : cutColumn χ (Y.compLpL 2 volume (energyValue J w)) =
      K.compLpL 2 volume (m1_box χ ω (X [] y))) :
    TopZeroHasRows (d+2)
      (cutColumn χ (Y.compLpL 2 volume (originalDriftForcing J κ (fun _ => 0) w)))
      (m2ReceiverXCost χ ω κ C) := by
  let z := transverseMask J A Y cmp w
  have val : cutColumn χ (energyValue J z) = K.compLpL 2 volume (m1_box χ ω (X [] y)) := by
    unfold z
    rw [transverseMask_value]
    exact hit
  have cost := m2_receiver_box_drift hn κ χ ω jet cap rad y hy K nk (energyValue J z)
    (fun i => energyGradient J i z) (energyValue_gradient J z) val
  rw [← tower_mask_drift hn J A Y cmp κ w,← m1_x_force_eq J hn]
  change TopZeroHasRows (d+2) (cutColumn χ (m1XForce J hn κ z)) _
  simp only [m1XForce,add_apply,smul_apply,sum_apply,comp_apply,neg_one_smul,neg_add_eq_sub]
  exact cost

end ThermalCrystals.Ground.LiftRegularity
