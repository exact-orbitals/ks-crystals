import ThermalCrystals.Ground.OneHoleJetLiftLocalThree
import ThermalCrystals.Ground.OneHoleJetLiftModeJet
import ThermalCrystals.Ground.OneHoleJetLiftModeOrderOps
import ThermalCrystals.Ground.LiftPhysicalDriftBudget

/-! # The physical even row and its singular gradient

Reflection acts on the full physical column after cutting and weighting.
Each Cartesian derivative reverses its sign. No radiality is assumed.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace Topology ContDiff
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal

namespace LiftRegularity
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem physical_order_three {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] [TopologicalSpace.SeparableSpace F] {u : Column 3 F} {B : ℝ}
    (paid : OneHolePhysicalThree u B) : OneHoleModeOrder 3 u B := by
  obtain ⟨g,p,w,d,m,b,h,t⟩ := paid
  rw [OneHoleModeOrder]
  refine ⟨m,g,w,?_⟩
  intro i
  rw [OneHoleModeOrder]
  refine ⟨b i,p i,d i,?_⟩
  intro j
  rw [OneHoleModeOrder]
  exact ⟨h i j,t i j⟩

end LiftRegularity

open private LiftRegularity.column_norm_sq LiftRegularity.tower_bound from
  ThermalCrystals.Ground.LiftPhysicalDriftBudget

end ThermalCrystals.Ground
