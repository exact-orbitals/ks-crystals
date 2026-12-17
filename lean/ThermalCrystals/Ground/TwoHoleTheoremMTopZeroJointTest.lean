import ThermalCrystals.Ground.TwoHoleTheoremMReceiverSeedFieldIMS

/-! # Read the joint top form test in receiver-outer orientation -/

noncomputable section
open MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace ENNReal ContDiff

namespace ThermalCrystals.Ground.LiftRegularity

variable {m n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem topJoint_scalar_pair {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (φ : Space n → ℝ) (hc : Continuous φ) (hs : HasCompactSupport φ)
    (u : Column n V) (v : V) :
    inner ℝ (∫ y, φ y • u y) v = ∫ y, φ y * inner ℝ (u y) v := by
  have hu := ((Lp.memLp u).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hc hs
  change (innerSLFlip ℝ v) (∫ y, φ y • u y) = _
  rw [← (innerSLFlip ℝ v).integral_comp_comm hu]
  exact integral_congr_ae (.of_forall fun _ => real_inner_smul_left _ _ _)

end ThermalCrystals.Ground.LiftRegularity
