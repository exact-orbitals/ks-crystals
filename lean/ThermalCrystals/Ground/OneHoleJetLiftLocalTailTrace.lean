import ThermalCrystals.Ground.OneHoleJetLiftLocalTailOrder
import ThermalCrystals.Ground.OneHoleJetLiftProjectedRecovery
import ThermalCrystals.Ground.PartialWaveSphereFluxBase
import ThermalCrystals.Ground.HilbertHardyMollification
import ThermalCrystals.Ground.HilbertHardyWeak

/-! # The first trace of the true high angular column

Testing against a differentiated radial kernel only sees degree one.
The cancellation holds before the limit in the smoothing radius. It
requires no evaluation of the physical weak derivative at a point.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace ContDiff Convolution ENNReal
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnEngine
open private probe_pair from ThermalCrystals.Ground.OneHoleJetLiftProjectedRecovery
open private ColumnEngine.sphL2_mem_harmUpTo from ThermalCrystals.Ground.GenericAngularPolynomial
open private real_column tail_pair from ThermalCrystals.Ground.OneHoleJetLiftLocalTailOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]
private local instance tailTraceRealInner : InnerProductSpace ℝ H := InnerProductSpace.complexToReal

end ThermalCrystals.Ground.LiftRegularity
