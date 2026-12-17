import ThermalCrystals.Ground.OneHoleJetLiftLocalTailTrace

/-! # The second trace of the high physical column

At each positive radius a mixed Cartesian derivative of a radial
test restricts to a polynomial of degree at most two on the sphere.
Test the actual projected column before passing to the mollifier limit.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace ContDiff Convolution
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnEngine
open private probe_pair from ThermalCrystals.Ground.OneHoleJetLiftProjectedRecovery
open private ColumnEngine.sphL2_mem_harmUpTo from ThermalCrystals.Ground.GenericAngularPolynomial
open private real_column tail_pair from ThermalCrystals.Ground.OneHoleJetLiftLocalTailOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
private local instance tailSecondTraceRealInner : InnerProductSpace ℝ H := InnerProductSpace.complexToReal

end ThermalCrystals.Ground.LiftRegularity
