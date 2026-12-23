module

public import ThermalCrystals.H1Basics
public import ThermalCrystals.ReferenceMeasure

/-! # The mean of `4 V ρ` -/

@[expose] public noncomputable section
open MeasureTheory
open scoped ENNReal

namespace ThermalCrystals.ForceBalance

/-- The mean of `4 W d` over the unit cell. -/
def nuclearMean (Λ : Lattice) (W d : Cell → ℝ) : ℝ :=
  4 * (∫ x, W x * d x ∂cellMeasure Λ) / Λ.vol

/-- The mean with respect to the normalized measure of the unit cell. -/
theorem nuclearMean_eq_haar (Λ : Lattice) (W d : Cell → ℝ) :
    nuclearMean Λ W d = ∫ x, 4 * W x * d x ∂μcell := by
  unfold nuclearMean
  rw [cellMeasure, integral_smul_measure, ENNReal.toReal_ofReal (vol_pos Λ).le, smul_eq_mul]
  simp_rw [mul_assoc (4:ℝ)]
  rw [integral_const_mul]
  field_simp [(vol_pos Λ).ne']

end ThermalCrystals.ForceBalance
