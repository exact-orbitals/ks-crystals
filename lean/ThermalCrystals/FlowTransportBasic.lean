import ThermalCrystals.FlowConfigMeasure

/-!
# Half-Jacobian flow transport on the canonical sector

The spatial map and Jacobian act in the physical supercell convention of `SectorKinetic`.
-/

open MeasureTheory Set Function Filter Topology
open scoped ContDiff ENNReal

noncomputable section

namespace ThermalCrystals

open ThermalCrystals.Flow

variable {N : ℕ}

/-- The inverse-flow half-Jacobian for the ordered coordinates. -/
def flowWeight (F : PeriodicFlow) (t : ℝ) (q : SectorConfig N) : ℝ :=
  Real.sqrt (configJac F (-t) q)

/-- A representative of the half-Jacobian pullback. -/
def flowValue (F : PeriodicFlow) (t : ℝ) (u : SectorConfig N → ℂ) (q : SectorConfig N) : ℂ :=
  (flowWeight F t q : ℂ) * u (configMap F (-t) q)

theorem integral_norm_sq_toLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u : α → ℂ} (hu : MemLp u 2 μ) : (∫ q, ‖u q‖ ^ 2 ∂μ) = ‖hu.toLp u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp] with q hq
  simp only [hq, real_inner_self_eq_norm_sq]

end ThermalCrystals
