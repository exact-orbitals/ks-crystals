import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterRhs

/-! # A scalar bound for the ordinary part of the first receiver test -/

noncomputable section
open MeasureTheory Filter ContinuousLinearMap
open scoped BoundedContinuousFunction ENNReal

namespace ThermalCrystals.Ground.LiftRegularity
open private x_component from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1BaseSource
open private column_norm_sq from ThermalCrystals.Ground.LiftPhysicalDriftBudget

variable {n : ℕ} {H F : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
local notation "IdH" => ContinuousLinearMap.id ℝ H

private theorem price_value : ‖energyValue (n := 3) IdH‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  have val : energyValue IdH u = energyTransverse IdH u :=
    Lp.ext ((IdH).coeFn_compLpL (energyTransverse IdH u))
  rw [val]
  exact (energyTransverse IdH).le_of_opNorm_le (energyTransverse_norm_le IdH) u

private theorem price_y_error (ω : Cutoff 3) :
    ‖topZeroChartErrorMap IdH ω‖ ≤
      ∑ t, (‖(cutDeriv t ω : Space 3 →ᵇ ℝ)‖ * Real.sqrt 2 +
        (1/2:ℝ) * ‖(cutDeriv t (cutDeriv t ω) : Space 3 →ᵇ ℝ)‖) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  rw [topZeroChartErrorMap_apply,Finset.sum_mul]
  apply (chartError_norm IdH ω u).trans
  apply Finset.sum_le_sum
  intro t _
  have v : ‖energyValue IdH u‖ ≤ ‖u‖ := by
    simpa only [one_mul] using (energyValue IdH).le_of_opNorm_le price_value u
  have g := (energyGradient IdH t).le_of_opNorm_le (energyGradient_norm_le IdH t) u
  simp only [add_mul,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left g (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left v (norm_nonneg _)) (by norm_num))

end ThermalCrystals.Ground.LiftRegularity
