import ThermalCrystals.Ground.PhysicalOriginalForcingGradient
import ThermalCrystals.Ground.LiftRadialDriftDerivativeBudget

/-! # Energy control of the differentiated ambient force in each coordinate -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The cost of differentiating one actual first-tag drift slot. -/
def firstDriftSlotCost (I : F →L[ℝ] H) (κ : ℝ) (j i : Fin n) (z : energyGraph n I) : ℝ :=
  Real.sqrt ((liftDriftConstant κ j [i])^2 * ((2/((n:ℝ)-2))^2 * ∑ k, ‖energyGradient I k z‖^2)) +
    liftDriftConstant κ j [] * ‖energyGradient I i z‖

/-- The full signed derivative is paid by the localized principal gradient,
the first mixed-energy vectors, and the two explicit mass product terms. -/
theorem maskedForcingDerivative_norm (hn : 2<n) (I : F →L[ℝ] H) (κ : ℝ) (θ : Cutoff n)
    (K : H →L[ℝ] H) (w : energyGraph n I) (z : Fin n → energyGraph n I)
    (dp : Fin n → Column n H) (i : Fin n) :
    ‖maskedForcingDerivative I κ θ K w z dp i‖ ≤ ‖dp i‖ + (∑ j, firstDriftSlotCost I κ j i (z j)) +
      (κ^2/2) * (‖cutColumn (cutDeriv i θ) (K.compLpL 2 volume (energyValue I w))‖ +
        ‖cutColumn θ (K.compLpL 2 volume (energyGradient I i w))‖) := by
  unfold maskedForcingDerivative
  apply (norm_add_le ..).trans
  apply add_le_add
  · apply (norm_add_le ..).trans (add_le_add (le_refl _) ?_)
    rw [norm_smul]
    simp only [norm_neg,norm_one,one_mul]
    apply (norm_sum_le ..).trans (Finset.sum_le_sum (fun j _ => ?_))
    exact radial_drift_derivative_budget hn κ j i (energyValue I (z j))
      (fun k => energyGradient I k (z j)) (energyValue_gradient I (z j))
  · rw [norm_smul,Real.norm_of_nonneg (by positivity : 0≤κ^2/2)]
    exact mul_le_mul_of_nonneg_left (norm_add_le ..) (by positivity)

end ThermalCrystals.Ground.LiftRegularity
