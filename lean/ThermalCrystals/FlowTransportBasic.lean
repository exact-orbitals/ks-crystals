module

public import ThermalCrystals.FlowTorus
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Integral.Pi
public import ThermalCrystals.SectorKinetic

/-! The integral of `|u|²` is the squared `L²` norm. -/

open MeasureTheory Set Function Filter Topology
open scoped ContDiff ENNReal

@[expose] public noncomputable section

namespace ThermalCrystals

open ThermalCrystals.Flow

theorem integral_norm_sq_toLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u : α → ℂ} (hu : MemLp u 2 μ) : (∫ q, ‖u q‖ ^ 2 ∂μ) = ‖hu.toLp u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp] with q hq
  simp only [hq, real_inner_self_eq_norm_sq]

end ThermalCrystals
