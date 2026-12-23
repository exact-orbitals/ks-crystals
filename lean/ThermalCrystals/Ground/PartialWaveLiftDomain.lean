module

public import ThermalCrystals.Ground.PartialWaveLift
public import ThermalCrystals.Ground.AngularCoefficientRadialDerivative
public import ThermalCrystals.Ground.AngularCoefficientIntegrable
public import ThermalCrystals.Ground.AngularHardyEnergy
public import ThermalCrystals.Ground.MixedSobolevPointValue

/-!
# Square-integrable radial derivative of a weak partial wave

The three-dimensional weak gradient supplies the radial coefficients used here. The
unweighted one-dimensional norm of the coefficient is finite by the Hardy
inequality, which controls the `d/r` term in the dimension change.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal InnerProductSpace

namespace ThermalCrystals.Ground

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
/-- The exact Jacobian cancellation for the dimension lift, with no integrability
requirement on the profile. -/
theorem partialWave_rescaled_lintegral (d : ℕ) {a : ℝ → H} (ha : StronglyMeasurable a) :
    (∫⁻ z : MixedSobolev.PartialWaveSpace d, ‖(‖z‖⁻¹)^d • a ‖z‖‖ₑ ^ 2) =
      partialWaveArea d * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r^2) * ‖a r‖ₑ^2 := by
  have hm : StronglyMeasurable (fun r : ℝ => r⁻¹^d • a r) :=
    (measurable_id.inv.pow_const d).stronglyMeasurable.smul ha
  rw [partialWave_lintegral_radial d (G := fun r => ‖r⁻¹^d • a r‖ₑ ^ 2) (hm.eNorm.pow_const 2)]
  congr 1
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r (hr : 0 < r)
  dsimp only
  rw [eNorm_smul, mul_pow, ← mul_assoc]
  congr 1
  have hx : ‖r⁻¹^d‖ₑ = ENNReal.ofReal (r⁻¹^d) := by
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hx, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show r^(2*d+2) = (r^d)^2 * r^2 by ring, inv_pow]
  field_simp

private theorem coefficient_sq_le (k : SphIdx) {f : Phys → H}
    (hs : StronglyMeasurable f) (hf : MemLp f 2 volume) :
    ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
      ‖angCoeff k f r‖ₑ^2 ≤ ∫⁻ u : sphere (0:Phys) 1, ‖f (r • (u:Phys))‖ₑ^2 ∂sphMeasure := by
  filter_upwards [ae_memLp_sphereSlice hs ((memLp_two_iff_lintegral hs.aestronglyMeasurable).1 hf)]
    with r hr
  rw [← parseval_sphere hr]
  exact le_tsum (fun i : SphIdx => ‖angCoeff i f r‖ₑ^2) k

theorem partialWave_coefficient_weighted_lt_top (k : SphIdx) {f : Phys → H}
    (hs : StronglyMeasurable f) (hf : MemLp f 2 volume) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r^2) * ‖angCoeff k f r‖ₑ^2 < ∞ := by
  have hi := (memLp_two_iff_lintegral hs.aestronglyMeasurable).1 hf
  rw [lintegral_polar_radial (hs.eNorm.pow_const 2)] at hi
  refine (lintegral_mono_ae ?_).trans_lt hi
  filter_upwards [coefficient_sq_le k hs hf] with r hr
  exact mul_le_mul_right hr _

theorem partialWave_coefficient_hardy_lt_top (k : SphIdx) {f : Phys → H} {g : Fin 3 → Phys → H}
    (hs : StronglyMeasurable f) (hf : MemLp f 2 volume) (hg : ∀ j, MemLp (g j) 2 volume)
    (hw : HasHilbertWeakGradient f g) :
    ∫⁻ r in Ioi (0 : ℝ), ‖angCoeff k f r‖ₑ^2 < ∞ := by
  have hi := angular_inverse_square_lt_top hf hg hw
  rw [angular_inverse_square_polar hs] at hi
  exact (lintegral_mono_ae (coefficient_sq_le k hs hf)).trans_lt hi

end ThermalCrystals.Ground
