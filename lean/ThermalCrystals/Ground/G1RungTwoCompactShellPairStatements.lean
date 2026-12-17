import ThermalCrystals.Ground.G1RungTwoFirstMixedShellStatements
import Mathlib.Topology.ContinuousMap.Compact
import ThermalCrystals.Ground.G1JointEulerMeasurabilityStatements

/-! # A compact physical model supplies the measured shell-matrix premises -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground

/-- A fixed measurable spectator projection and amplitude pass a jointly
smooth compact exterior model to the literal shell pair. The numerical
budget remains a separate, explicitly stated scalar estimate. -/
def g1_rungTwo_compact_shell_pair_statement : Prop :=
  ∀ {S : Lattice} {n : ℕ} {D : Type*} [TopologicalSpace D] [CompactSpace D] [T2Space D]
    [MeasurableSpace D] [BorelSpace D] {X Y : Set Phys}, IsOpen X → IsOpen Y →
    ∀ (q : ColumnIndex' n → D), Measurable q →
    ∀ (a : ColumnIndex' n → ℝ), BddSymbol a →
    ∀ (F : Phys × Phys → C(D, ℝ)), ContDiffOn ℝ ∞ F (X ×ˢ Y) →
    ∀ (b : Phys × Phys → ColumnIndex' n → ℝ),
    (∀ z ∈ X ×ˢ Y, ∀ p, b z p = a p * F z (q p)) →
    ∀ {O W : Set Phys}, MeasurableSet O → MeasurableSet W → O ⊆ X → W ⊆ Y →
    ∀ C : ℝ,
    let b₁ (z : Phys × Phys) (p : ColumnIndex' n) :=
      g1EulerSymbol 1 (fun x => b (x,z.2) p) z.1
    (∀ z ∈ O ×ˢ W, ∀ p, |b z p| ≤ C ∧ |b₁ z p| ≤ C) →
      G1RungTwoShellPair S n O W C b b₁

end ThermalCrystals.Ground
