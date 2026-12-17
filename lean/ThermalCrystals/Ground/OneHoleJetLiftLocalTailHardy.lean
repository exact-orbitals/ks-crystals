import ThermalCrystals.Ground.OneHoleJetLiftLocalTailTrace
import ThermalCrystals.Ground.HilbertHardyIntegral
import ThermalCrystals.Ground.SobolevTraceEmbedding
import ThermalCrystals.PhysicalSmearChoice

/-! # Inverse fourth moment of the derivative of a physical angular tail

Only the auxiliary convolution uses a radial approximate identity.
Its shrinking radii are unrelated to the fixed observation smear. The
H² representatives of the first weak derivatives give convergence
without any trace hypothesis on the underlying column.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace ContDiff Convolution ENNReal
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnEngine
open PhysicalBoundary ContinuousLinearMap
open private hardy_fatou from ThermalCrystals.Ground.HilbertHardyWeak
open private real_bound from ThermalCrystals.Ground.HilbertHardyIntegral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]
private local instance tailHardyRealInner : InnerProductSpace ℝ H := InnerProductSpace.complexToReal

end ThermalCrystals.Ground.LiftRegularity
