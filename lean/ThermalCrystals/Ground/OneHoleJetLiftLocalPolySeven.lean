import ThermalCrystals.Ground.OneHoleJetLiftLocalTailCoordPoles
import ThermalCrystals.Ground.OneHoleJetLiftLocalTailCoordCommutator
import ThermalCrystals.Ground.OneHoleJetLiftLocalFiveSource
import ThermalCrystals.Ground.OneHoleJetLiftLocalTailFour
import ThermalCrystals.Ground.OneHoleJetLiftRegularRadial
import ThermalCrystals.Ground.OneHoleJetLiftTagGaugedRow

/-! # First linear column in the degree-five polynomial induction

Get both H⁶ inputs from the degree-four coordinate estimate, after
raising the tail floor. The remaining forcing norm is stated on
the same physical graph, before any split into drift and cutoff.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
open private tail_read_cut from ThermalCrystals.Ground.OneHoleJetLiftLocalTailFour
open private ColumnEngine.class_eq_of_coeff ColumnEngine.coeff_tail from
  ThermalCrystals.Ground.GenericAngularGradientProjection
attribute [local instance] InnerProductSpace.complexToReal

theorem oneHole_raise_tail_order {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {k d s : ℕ} {T : ℝ}
    (le : k ≤ d) (u : Column 3 H) (paid : OneHoleModeOrder s (angularTail k u) T) :
    OneHoleModeOrder s (angularTail d u) (oneHoleTailOrderCost s T) := by
  have eq : angularTail d (angularTail k u) = angularTail d u := by
    apply ColumnEngine.class_eq_of_coeff
    intro e
    filter_upwards [ColumnEngine.coeff_tail e d (angularTail k u),ColumnEngine.coeff_tail e k u,
      ColumnEngine.coeff_tail e d u] with r x y z
    rw [x,y,z]
    by_cases h : e.1 < d
    · simp only [if_pos h,zero_smul]
    · rw [if_neg (show ¬ e.1 < k by omega),one_smul]
  rw [← eq]
  exact oneHole_local_tail_order d s _ paid

end ThermalCrystals.Ground
