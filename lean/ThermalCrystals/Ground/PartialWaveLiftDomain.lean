import ThermalCrystals.Ground.PartialWaveLiftWeak
import ThermalCrystals.Ground.AngularHardyEnergy

/-!
# Square-integrable radial derivative of a weak partial wave

The three-dimensional weak gradient supplies the radial coefficients used here. The
unweighted one-dimensional norm of the coefficient is finite by the physical Hardy
inequality, which controls the `d/r` term in the dimension change.
-/

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal InnerProductSpace

namespace ThermalCrystals.Ground

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
/-- The exact Jacobian cancellation for the dimension lift, with no integrability
requirement on the profile. -/
theorem partialWave_rescaled_lintegral (d : ℕ) {a : ℝ → H} (ha : StronglyMeasurable a) :
    (∫⁻ z : PartialWaveSpace d, ‖(‖z‖⁻¹)^d • a ‖z‖‖ₑ ^ 2) =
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

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
private theorem lifted_radial_memLp (d : ℕ) {a : ℝ → H} (ha : StronglyMeasurable a)
    (hi : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r^2) * ‖a r‖ₑ^2 < ∞) :
    MemLp (fun z : PartialWaveSpace d => ‖z‖⁻¹^d • a ‖z‖) 2 volume := by
  have hm : StronglyMeasurable (fun z : PartialWaveSpace d => ‖z‖⁻¹^d • a ‖z‖) :=
    (measurable_norm.inv.pow_const d).stronglyMeasurable.smul (ha.comp_measurable measurable_norm)
  apply (memLp_two_iff_lintegral hm.aestronglyMeasurable).2
  rw [partialWave_rescaled_lintegral d ha]
  exact ENNReal.mul_lt_top (partialWaveArea_ne_top _).lt_top hi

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

/-- The lifted wave and its actual radial weak derivative have the required ambient
`L²(ℝ^(2d+3))` bounds, using just the physical three-dimensional Sobolev data. -/
theorem partialWave_lifted_memLp (d : ℕ) (Y : Fin (2*d+1))
    {f : Phys → H} {g : Fin 3 → Phys → H}
    (hs : StronglyMeasurable f) (hgs : ∀ j, StronglyMeasurable (g j))
    (hf : MemLp f 2 volume) (hg : ∀ c, MemLp (g c) 2 volume) (hw : HasHilbertWeakGradient f g) :
    MemLp (fun z : PartialWaveSpace d => ‖z‖⁻¹^d • angCoeff ⟨d,Y⟩ f ‖z‖) 2 volume ∧
      MemLp (fun z : PartialWaveSpace d => partialWaveDerivative d (angCoeff ⟨d,Y⟩ f)
        (angCoeff ⟨d,Y⟩ (radialGradientField g)) ‖z‖) 2 volume := by
  let k : SphIdx := ⟨d,Y⟩
  let a := angCoeff k f
  let b := angCoeff k (radialGradientField g)
  have ha := stronglyMeasurable_angCoeff k hs
  have hb := stronglyMeasurable_angCoeff k (stronglyMeasurable_radialGradientField hgs)
  refine ⟨lifted_radial_memLp d ha (partialWave_coefficient_weighted_lt_top k hs hf), ?_⟩
  have hbL := lifted_radial_memLp d hb (partialWave_coefficient_weighted_lt_top k
    (stronglyMeasurable_radialGradientField hgs) (radialGradientField_memLp hg))
  have hdivi : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r^2) * ‖r⁻¹ • a r‖ₑ^2 < ∞ := by
    refine (le_of_eq (setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_)).trans_lt
      (partialWave_coefficient_hardy_lt_top k hs hf hg hw)
    change ENNReal.ofReal (r^2) * ‖r⁻¹ • a r‖ₑ^2 = ‖a r‖ₑ^2
    rw [eNorm_smul, mul_pow, ← mul_assoc, ← ofReal_norm, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr),
      ← ENNReal.ofReal_pow (inv_nonneg.2 hr.le), ← ENNReal.ofReal_mul (sq_nonneg _)]
    simp [hr.ne']
  have hdivL := lifted_radial_memLp d (a := fun r => r⁻¹ • a r)
    (measurable_id.inv.stronglyMeasurable.smul ha) hdivi
  apply (hbL.sub (hdivL.const_smul (d : ℝ))).ae_eq
  filter_upwards with z
  simp only [partialWaveDerivative, Pi.sub_apply, Pi.smul_apply, smul_sub, smul_smul, div_eq_mul_inv]
  congr 2
  ring

end ThermalCrystals.Ground
