import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroOrderedEnergy

/-! # Transfer the full bottom energy onto the matched top word -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff

namespace ThermalCrystals.Ground.TopZero
open LiftRegularity

variable {d : ℕ}
local notation "P" => PartialWaveSpace d × Phys
local notation "N" => (2 * d + 3)
local notation "partX" => twoHoleTheoremM_part
local notation "Jet" H:max => List (Fin N) → List (Fin 3) → P → H

variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]

private theorem form_test_int {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    {O : Set P} (hO : MeasurableSet O) {s : ℝ} (hy : ∀ z ∈ O, z.2 ∈ closedBall (0 : Phys) s)
    (B : Phys → Q →L[ℂ] ℂ) (hB : Continuous B)
    {a : PartialWaveSpace d → ℝ} {b : Phys → ℝ}
    (ha : ContDiff ℝ ∞ a) (ca : HasCompactSupport a) (hb : ContDiff ℝ ∞ b) (cb : HasCompactSupport b)
    (inside : tsupport a ×ˢ tsupport b ⊆ O) {V : P → Q} (hV : MemLp V 2 volume) :
    Integrable (fun z : P => (a z.1 * b z.2) • B z.2 (V z)) := by
  obtain ⟨q, hq, e⟩ := form_mem_on_chart hO hy B hB V hV
  apply (pair_integrable ha.continuous ca hb.continuous cb hq).congr
  filter_upwards with z
  by_cases hz : z ∈ O
  · rw [e hz]
  · have outside : z ∉ tsupport (twoHoleTheoremMTensor a b) :=
      fun h => hz (inside (twoHoleTheoremMTensor_tsupport a b h))
    have h := image_eq_zero_of_notMem_tsupport outside
    change a z.1 * b z.2 = 0 at h
    rw [h, zero_smul, zero_smul]

end ThermalCrystals.Ground.TopZero
