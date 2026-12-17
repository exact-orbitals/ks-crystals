import ThermalCrystals.FlowChangeOfVariables
import ThermalCrystals.SectorKinetic

/-! The product change of variables on ordered spatial and spin coordinates. -/

open MeasureTheory Set Function Filter Topology
open scoped ENNReal BigOperators

noncomputable section

namespace ThermalCrystals.Flow

/-- The configuration map applies the same one-electron flow in each spatial
coordinate and leaves each spin coordinate fixed. -/
def configMap (F : PeriodicFlow) (t : ℝ) {N : ℕ} (q : SectorConfig N) : SectorConfig N :=
  fun i => (F.cellMap t (q i).1, (q i).2)

/-- The configuration Jacobian is the product of one-electron Jacobians. -/
def configJac (F : PeriodicFlow) (t : ℝ) {N : ℕ} (q : SectorConfig N) : ℝ :=
  ∏ i, F.cellJac t (q i).1

end ThermalCrystals.Flow
