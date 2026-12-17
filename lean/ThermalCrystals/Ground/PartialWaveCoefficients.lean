import ThermalCrystals.Ground.AngularProjection

/-! # Individual spherical harmonic coefficient maps

The coefficient belonging to a normalized spherical harmonic is a contraction into
the radial space with measure `r² dr`. This form of the coefficient is independent
of the representative chosen in the ambient three-dimensional L² space.
-/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal InnerProductSpace
namespace ThermalCrystals.Ground

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The radial Jacobian measure on positive radii in three dimensions. -/
def angularCoeffMeasure : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun r : ℝ => ENNReal.ofReal (r^2))

private theorem coeff_energy_le (k : SphIdx) {u : Phys → H} (hu : StronglyMeasurable u) :
    (∫⁻ r, ‖angCoeff k u r‖ₑ^2 ∂angularCoeffMeasure) ≤ ∫⁻ x, ‖u x‖ₑ^2 := by
  obtain ⟨d,i⟩ := k
  have m : Measurable (fun r : ℝ => ENNReal.ofReal (r^2)) := by fun_prop
  rw [angularCoeffMeasure, lintegral_withDensity_eq_lintegral_mul (volume.restrict (Ioi 0)) m
    ((stronglyMeasurable_angCoeff ⟨d,i⟩ hu).eNorm.pow_const 2)]
  apply le_trans _ (lintegral_partialWave_le d hu)
  rw [lintegral_partialWave_eq d hu]
  apply lintegral_mono
  intro r
  exact mul_le_mul_right (Finset.single_le_sum (f := fun a : Fin (2*d+1) => ‖angCoeff ⟨d,a⟩ u r‖ₑ^2)
    (fun _ _ => bot_le) (Finset.mem_univ i)) _


end ThermalCrystals.Ground
