import ThermalCrystals.Ground.OneHoleJetLiftLocalFormEnergy
import ThermalCrystals.Ground.OneHoleJetLiftAxisPrivate
import ThermalCrystals.Ground.OneHoleJetLiftLocalEven

/-! # Fifth derivatives from the original masked equation

Apply the double difference law after one fixed difference on the
already cut row. The signed right side loses three orders and the
weaker spectator column loses four. All steps can cross the boundary.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal

namespace LiftRegularity
open private quotient_successor from ThermalCrystals.Ground.OneHoleJetLiftSecond
open private difference_law_again from ThermalCrystals.Ground.OneHoleJetLiftThird

variable {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]

theorem oneHole_order_from_steps {s : ℕ} {u : Column 3 H} {X B : ℝ}
    (o : OneHoleModeOrder s u X) (le : X ≤ B)
    (step : ∀ (j : Fin 3) (t : ℝ),
      OneHoleModeOrder s (difference (EuclideanSpace.single j 1) t u) B) :
    OneHoleModeOrder (s+1) u B := by
  induction s generalizing u with
  | zero =>
    rw [OneHoleModeOrder]
    exact ⟨(oneHole_order_mass o).trans le,oneHole_gradient_of_steps u step⟩
  | succ s ih =>
    rw [OneHoleModeOrder] at o ⊢
    obtain ⟨m,g,w,d⟩ := o
    refine ⟨m.trans le,g,w,fun i => ih (d i) ?_⟩
    intro j t
    have h := step j t
    rw [OneHoleModeOrder] at h
    obtain ⟨_,f,v,p⟩ := h
    have eq := tendsto_nhds_unique (difference_tendsto _ _ v i)
      (difference_tendsto _ _ (oneHole_difference_weak u g w (EuclideanSpace.single j 1) t) i)
    rw [← eq]
    exact p i

end LiftRegularity
end ThermalCrystals.Ground
