import ThermalCrystals.Ground.LiftedSourceShellStatements

/-! # Angular projection on a single shell -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

universe u

namespace ThermalCrystals.Ground

open private coeff_energy_le from ThermalCrystals.Ground.PartialWaveCoefficients

/-- Angular projection and radial cutoffs commute, so the Jacobian cancellation of the
normalized lift gives the shell estimate without requiring global square integrability. -/
theorem liftedSource_shell_projection_holds : liftedSource_shell_projection_statement.{u} := by
  intro H _ _ _ k a f hf s t
  let A : Set Phys := {x | s ≤ ‖x‖ ∧ ‖x‖ ≤ t}
  let B : Set (PartialWaveSpace k) := {X | s ≤ ‖X‖ ∧ ‖X‖ ≤ t}
  have hA : MeasurableSet A := measurableSet_Icc.preimage measurable_norm
  have hB : MeasurableSet B := measurableSet_Icc.preimage measurable_norm
  let fA := A.indicator f
  have hfA : StronglyMeasurable fA := hf.indicator hA
  let e : SphIdx := ⟨k, a⟩
  have hcoeff (r : ℝ) (hr : 0 ≤ r) :
      angCoeff e fA r = (Icc s t).indicator (angCoeff e f) r := by
    have hnorm (ω : sphere (0 : Phys) 1) : ‖r • (ω : Phys)‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, norm_eq_of_mem_sphere ω, mul_one]
    by_cases h : r ∈ Icc s t
    · rw [indicator_of_mem h]
      unfold angCoeff
      apply integral_congr_ae
      filter_upwards with ω
      rw [show fA (r • (ω : Phys)) = f (r • (ω : Phys)) from
        indicator_of_mem (show r • (ω : Phys) ∈ A from by
          simpa only [A, mem_ofPred_eq, mem_Icc, hnorm] using h) f]
    · rw [indicator_of_notMem h]
      unfold angCoeff
      have hz (ω : sphere (0 : Phys) 1) : fA (r • (ω : Phys)) = 0 :=
        indicator_of_notMem (show r • (ω : Phys) ∉ A from by
          simpa only [A, mem_ofPred_eq, mem_Icc, hnorm] using h) f
      simp only [hz, smul_zero, integral_zero]
  let F : PartialWaveSpace k → ℝ≥0∞ := fun X => ‖‖X‖⁻¹ ^ k • angCoeff e f ‖X‖‖ₑ ^ 2
  have eB (X : PartialWaveSpace k) :
      B.indicator F X = ‖‖X‖⁻¹ ^ k • angCoeff e fA ‖X‖‖ₑ ^ 2 := by
    rw [hcoeff _ (norm_nonneg X)]
    by_cases h : X ∈ B
    · rw [indicator_of_mem h, indicator_of_mem (show ‖X‖ ∈ Icc s t from h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (show ‖X‖ ∉ Icc s t from h)]
      simp
  have eA (x : Phys) : ‖fA x‖ₑ ^ 2 = A.indicator (fun x => ‖f x‖ₑ ^ 2) x := by
    by_cases h : x ∈ A
    · rw [show fA x = f x from indicator_of_mem h _, indicator_of_mem h]
    · rw [show fA x = 0 from indicator_of_notMem h _, indicator_of_notMem h]
      simp
  change (∫⁻ X in B, F X) ≤ partialWaveArea k * (∫⁻ x in A, ‖f x‖ₑ ^ 2)
  calc
    (∫⁻ X in B, F X) = ∫⁻ X, ‖‖X‖⁻¹ ^ k • angCoeff e fA ‖X‖‖ₑ ^ 2 := by
      rw [← lintegral_indicator hB]
      exact lintegral_congr eB
    _ = partialWaveArea k * (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * ‖angCoeff e fA r‖ₑ ^ 2) :=
      partialWave_rescaled_lintegral k (stronglyMeasurable_angCoeff e hfA)
    _ ≤ partialWaveArea k * (∫⁻ x, ‖fA x‖ₑ ^ 2) := by
      have h := coeff_energy_le e hfA
      rw [angularCoeffMeasure, lintegral_withDensity_eq_lintegral_mul _
        (f := fun r : ℝ => ENNReal.ofReal (r ^ 2)) (by fun_prop)
        ((stronglyMeasurable_angCoeff e hfA).eNorm.pow_const 2)] at h
      gcongr
      exact h
    _ = partialWaveArea k * (∫⁻ x in A, ‖f x‖ₑ ^ 2) := by
      simp_rw [eA]
      rw [lintegral_indicator hA]

end ThermalCrystals.Ground
