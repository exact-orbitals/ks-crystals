import ThermalCrystals.Ground.LiftChartCutoff

/-! # A chart cutoff equal to one on the test support is invisible to the probe -/

noncomputable section
open MeasureTheory Set Filter
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- If the cutoff is one on the support of the test, cutting before probing changes nothing. -/
theorem probe_cutColumn_of_one (χ : Cutoff n) {φ : Space n → ℝ} (b : MemLp φ 2 volume)
    (one : ∀ x ∈ tsupport φ, χ x = 1) (f : Column n H) :
    probe (H := H) b (cutColumn χ f) = probe (H := H) b f := by
  rw [probe_apply, probe_apply]
  apply integral_congr_ae
  filter_upwards [cutColumn_ae χ f] with x e
  by_cases h : x ∈ tsupport φ
  · rw [e, one x h, one_smul]
  · rw [image_eq_zero_of_notMem_tsupport h, zero_smul, zero_smul]

end ThermalCrystals.Ground.LiftRegularity
