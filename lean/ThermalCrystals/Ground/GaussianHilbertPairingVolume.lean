module

public import ThermalCrystals.Ground.GaussianPolynomialMoments
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import ThermalCrystals.Defs

/-!
# Gaussian pairings as volume integrals
-/

@[expose] public noncomputable section
open MeasureTheory
open scoped ENNReal NNReal

namespace ThermalCrystals.Ground

local notation "μ" => degreeGaussianMeasure

/-- The positive Gaussian weight as a nonnegative real number. -/
private def gaussianNNWeight (x : Phys) : ℝ≥0 :=
  (Real.exp (-(‖x‖ ^ 2) / 2)).toNNReal

private theorem gaussianNNWeight_measurable : Measurable gaussianNNWeight := by
  unfold gaussianNNWeight
  fun_prop

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A pairing in the Gaussian measure is a volume pairing with the Gaussian in the test. -/
theorem gaussianHilbertPairing_to_volume {F : Phys → H} (a : Phys → ℝ) :
    (∫ x, a x • F x ∂μ) =
      ∫ x, (Real.exp (-(‖x‖ ^ 2) / 2) * a x) • F x := by
  change (∫ x, a x • F x ∂(volume.withDensity fun x => (gaussianNNWeight x : ℝ≥0∞))) = _
  rw [integral_withDensity_eq_integral_smul gaussianNNWeight_measurable]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change (gaussianNNWeight x : ℝ) • (a x • F x) = _
  rw [smul_smul]
  simp only [gaussianNNWeight, Real.coe_toNNReal _ (Real.exp_pos _).le]

/-- The volume pairing is integrable when the test and the field are in Gaussian `L²`. -/
theorem gaussianHilbertPairing_integrable_to_volume {F : Phys → H} {a : Phys → ℝ}
    (ha : MemLp a 2 μ) (hF : MemLp F 2 μ) :
    Integrable (fun x => (Real.exp (-(‖x‖ ^ 2) / 2) * a x) • F x)
      (volume : Measure Phys) := by
  have h : Integrable (fun x => a x • F x) μ := memLp_one_iff_integrable.1 (ha.smul hF)
  change Integrable (fun x => a x • F x)
    (volume.withDensity fun x => (gaussianNNWeight x : ℝ≥0∞)) at h
  have h' := (integrable_withDensity_iff_integrable_smul gaussianNNWeight_measurable).1 h
  refine h'.congr (ae_of_all _ fun x => ?_)
  change (gaussianNNWeight x : ℝ) • (a x • F x) = _
  rw [smul_smul]
  simp only [gaussianNNWeight, Real.coe_toNNReal _ (Real.exp_pos _).le]

end ThermalCrystals.Ground
