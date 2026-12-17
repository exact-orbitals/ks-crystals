import ThermalCrystals.Ground.G1EulerSymbolRowStatements
import ThermalCrystals.Ground.TheoremJBSourceMultiplier
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.ContinuousMap.Compact

/-! # Measurable physical shell symbols from a joint compact model -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace ThermalCrystals.Ground

/-- First-tag dilation on the product, leaving the receiver coordinate fixed. -/
def g1JointFirstEuler {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] :
    ℕ → (Phys × Phys → B) → Phys × Phys → B
  | 0, F => F
  | j+1, F => fun z => fderiv ℝ (g1JointFirstEuler j F) z (z.1,0)

/-- Joint Euler rows of a smooth compact model are the scalar first-tag
Euler rows on each receiver slice. The model supplies the jointly measurable
shell symbols required by the mixed product test. -/
def g1_joint_euler_measurability_statement : Prop :=
  ∀ {n : ℕ} {D : Type*} [TopologicalSpace D] [CompactSpace D] [T2Space D]
    [MeasurableSpace D] [BorelSpace D] {X Y : Set Phys}, IsOpen X → IsOpen Y →
    ∀ (q : ColumnIndex' n → D), Measurable q →
    ∀ (a : ColumnIndex' n → ℝ), Measurable a →
    ∀ (F : Phys × Phys → C(D, ℝ)), ContDiffOn ℝ ∞ F (X ×ˢ Y) →
    let b (j : ℕ) (z : Phys × Phys) (p : ColumnIndex' n) :=
      a p * g1JointFirstEuler j F z (q p)
    (∀ j p y, y ∈ Y → ∀ x ∈ X,
      g1EulerSymbol j (fun u => b 0 (u,y) p) x = b j (x,y) p) ∧
    (∀ j {A : Set (Phys × Phys)}, MeasurableSet A → A ⊆ X ×ˢ Y →
      Measurable (fun e : (Phys × Phys) × ColumnIndex' n =>
        A.indicator (fun z => b j z e.2) e.1))

end ThermalCrystals.Ground
