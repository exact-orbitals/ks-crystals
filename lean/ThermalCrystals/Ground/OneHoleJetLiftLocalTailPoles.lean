import ThermalCrystals.Ground.OneHoleJetLiftLocalTailSecondTrace
import ThermalCrystals.Ground.OneHoleJetLiftLocalTailHardy
import ThermalCrystals.Ground.CrossRadiusExtraction
import ThermalCrystals.Ground.OneHoleJetLiftLocalFivePole
import ThermalCrystals.Ground.LiftPhysicalDriftBudget

/-! # The two singular weights in the third derivative of radial drift

Use the Cartesian third-order jet of a first derivative. Both poles
are paid by that same seminorm, uniformly in the angular threshold.
The shrinking convolution kernels are only used to prove the inequality.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace ContDiff Convolution ENNReal
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnEngine PhysicalBoundary ContinuousLinearMap
open private hardy_fatou from ThermalCrystals.Ground.HilbertHardyWeak
open private real_bound from ThermalCrystals.Ground.HilbertHardyIntegral
open private column_norm_sq tower_bound from ThermalCrystals.Ground.LiftPhysicalDriftBudget

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
private local instance tailPolesRealInner : InnerProductSpace ℝ H := InnerProductSpace.complexToReal

end ThermalCrystals.Ground.LiftRegularity
