module

public import ThermalCrystals.Ground.AxisBootstrapTaylor
public import Mathlib.Analysis.Asymptotics.Lemmas

/-! # Passage from dyadic test balls to the full joint Euclidean neighborhood -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter Function
open scoped Topology ContDiff Asymptotics
namespace ThermalCrystals.Ground.AxisBootstrap

/-- The Euclidean joint radius dominates the product norm. -/
theorem norm_le_radius {d : ℕ} (w : Chart d) : ‖w‖≤radius w := by
  change max ‖w.1‖ ‖w.2‖≤Real.sqrt (‖w.1‖^2+‖w.2‖^2)
  apply max_le <;> apply Real.le_sqrt_of_sq_le <;> nlinarith [sq_nonneg ‖w.1‖,sq_nonneg ‖w.2‖]

end ThermalCrystals.Ground.AxisBootstrap
