import ThermalCrystals.Ground.TwoHoleTheoremMReceiverSeedDifference
import ThermalCrystals.Ground.LiftInteriorSquaredMask

/-! # Padded receiver localization before taking the finite differences -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology BoundedContinuousFunction

namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {F H Y : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

open private partial_commutator from ThermalCrystals.Ground.LiftChartCommutator

private theorem receiver_form_action_cut (B : Lp (F →L[ℝ] F) ∞ (volume : Measure (Space n)))
    (ξ : Cutoff n) (u : Column n F) :
    secondTagFormAction B (cutColumn ξ u) = cutColumn ξ (secondTagFormAction B u) := by
  apply Lp.ext
  filter_upwards [secondTagFormAction_ae B (cutColumn ξ u), secondTagFormAction_ae B u,
    cutColumn_ae ξ u, cutColumn_ae ξ (secondTagFormAction B u)] with y h1 h2 h3 h4
  rw [h1, h4, h3, h2, map_smul]

/-- The varying receiver coefficient is multiplication in the receiver
variable, so it contributes no derivative of the chart cutoff. -/
theorem receiver_varyingPair_cut (I : F →L[ℝ] H)
    (B : Lp (F →L[ℝ] F) ∞ (volume : Measure (Space n)))
    (ξ : Cutoff n) (w θ : energyGraph n I) :
    secondTagVaryingPair I B (cutEnergy I ξ w) θ =
      secondTagVaryingPair I B w (cutEnergy I ξ θ) -
        inner ℝ (chartError I ξ w) (energyValue I θ) := by
  unfold secondTagVaryingPair
  rw [cutEnergy_transverse, cutEnergy_transverse, receiver_form_action_cut,
    cutColumn_symmetric ξ (secondTagFormAction B (energyTransverse I w)) (energyTransverse I θ)]
  simp only [partial_commutator I ξ w θ, Finset.sum_sub_distrib, ← Finset.mul_sum, chartError, sum_inner]
  ring


/-- The coefficient cap sees only the fixed support of the actual old
masked row after the same padded chart cutoff. -/
theorem receiver_seed_masked_predecessor_support (I : F →L[ℝ] H)
    (A : F →L[ℝ] F) (ξ : Cutoff n) (w : energyGraph n I) :
    let u := A.compLpL 2 volume (energyTransverse I (cutEnergy I ξ w))
    ∀ᵐ y ∂volume, y ∉ tsupport (⇑ξ) → u y = 0 := by
  intro u
  have h : u = cutColumn ξ (A.compLpL 2 volume (energyTransverse I w)) := by
    rw [show u = A.compLpL 2 volume (energyTransverse I (cutEnergy I ξ w)) by rfl,
      cutEnergy_transverse, cutColumn_compLp]
  rw [h]
  filter_upwards [cutColumn_ae ξ (A.compLpL 2 volume (energyTransverse I w))] with y hy
  intro notin
  rw [hy, image_eq_zero_of_notMem_tsupport notin, zero_smul]

end ThermalCrystals.Ground.LiftRegularity
