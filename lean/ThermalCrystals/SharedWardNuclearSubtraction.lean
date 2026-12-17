import ThermalCrystals.H1Basics
import ThermalCrystals.WeakDensityFloor

/-! # Restoring the physical zero mode in the signed Coulomb equation

After inversion of the kinetic stress and regular force, the nonzero modes give
a mean-zero field `a`. The constant needed for the density Laplacian is the
average of `4 W d` in physical volume. The difference between the full motif
potential and its short nuclear part is bounded on the primitive cell. -/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace ThermalCrystals.SharedWard

/-- The nuclear average in physical primitive volume. -/
def nuclearMean (Λ : Lattice) (W d : Cell → ℝ) : ℝ :=
  4 * (∫ x, W x * d x ∂cellMeasure Λ) / Λ.vol

theorem nuclearMean_eq_haar (Λ : Lattice) (W d : Cell → ℝ) :
    nuclearMean Λ W d = ∫ x, 4 * W x * d x ∂μcell := by
  unfold nuclearMean
  rw [cellMeasure, integral_smul_measure, ENNReal.toReal_ofReal (vol_pos Λ).le, smul_eq_mul]
  simp_rw [mul_assoc (4:ℝ)]
  rw [integral_const_mul]
  field_simp [(vol_pos Λ).ne']



end ThermalCrystals.SharedWard
