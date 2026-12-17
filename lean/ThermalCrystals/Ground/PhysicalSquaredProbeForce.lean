import ThermalCrystals.Ground.PhysicalVaryingTagCutIMS
import ThermalCrystals.Ground.GenericConormalOperatorTransport
import ThermalCrystals.Ground.GenericAngularTransverseMask

/-! # The angular force equation on the full range of a squared spectator gate -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace ContDiff ENNReal
namespace ThermalCrystals.Ground
open LiftRegularity ColumnEngine TransverseDomain
open private observe_selfAdjoint from ThermalCrystals.Ground.GenericAngularTransverseMask
local notation "μ" => (volume : Measure Phys)

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
local instance : InnerProductSpace ℝ K := InnerProductSpace.rclikeToReal ℂ K
local notation "H" => Lp K 2 μ

end ThermalCrystals.Ground
