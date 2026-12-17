import ThermalCrystals.Ground.TheoremJInstanceAssembly

/-!
# Theorem J (R-inst): constants are integrable on the chart ball

A constant function is integrable on the chart ball `ball 0 L`; `ShortWeak` and `DefectWeak` use it
for their constant bounds.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology
namespace ThermalCrystals.Ground
open AxisBootstrap

variable {d : ℕ} {L : ℝ}

namespace TheoremJSourceConvergent

theorem integrableOn_const_ball (C : ℝ) : IntegrableOn (fun _ : Chart d => C) (ball 0 L) :=
  integrableOn_const (measure_ball_lt_top (x := (0 : Chart d)) (r := L)).ne

end TheoremJSourceConvergent

end ThermalCrystals.Ground
