import ThermalCrystals.Ground.G1OperatorLeibnizStatements
import ThermalCrystals.Ground.TheoremJBSourceMultiplier

/-! # One physical mixed shell row and its weak successor -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff InnerProductSpace Topology

namespace ThermalCrystals.Ground.ColumnEngine
/-- A single physical source successor on a T2 shell. The two symbols are
the normalized multiplier and its conormal successor. The scalar
pointwise bound on each pays for its action on the padded 2B (`twoHole_conormal_tail_2B_statement`) column.
Measurability is required only of the scalar symbols, and the joint jet
probing uses no operator-norm smoothness. -/
def g1_mixed_shell_spectator_successor_statement : Prop :=
  ∀ {S : Lattice} {n : ℕ}
    [_hsep : TopologicalSpace.SeparableSpace (ColumnSpace' S n)]
    (V : ConormalGenerator) {t B D ε : ℝ} (_ht : 0 < t) (_hD : 0 ≤ D) (d k : ℕ)
    {Y : Set Phys} (_hY : MeasurableSet Y)
    (u v : Phys × Phys → ColumnSpace' S n)
    (m q : Phys × Phys → ColumnIndex' n → ℝ),
    let O : Set Phys := {x | t / 2 < ‖x‖ ∧ ‖x‖ < 2 * t}
    let A := O ×ˢ Y
    let μ := (volume : Measure (Phys × Phys)).restrict A
    MemLp u 2 μ → MemLp v 2 μ →
    t ^ (-(3 : ℝ)) * (∫ z, ‖u z‖ ^ 2 ∂μ) ≤ (B * t ^ ((d : ℝ) - ε)) ^ 2 →
    t ^ (-(3 : ℝ)) * (∫ z, ‖v z‖ ^ 2 ∂μ) ≤ (B * t ^ ((d : ℝ) - ε)) ^ 2 →
    Measurable (fun z : (Phys × Phys) × ColumnIndex' n => A.indicator (fun x => m x z.2) z.1) →
    Measurable (fun z : (Phys × Phys) × ColumnIndex' n => A.indicator (fun x => q x z.2) z.1) →
    (∀ z ∈ A, BddSymbol (m z) ∧ BddSymbol (q z)) →
    (∀ z ∈ A, ∀ p, |m z p| ≤ D * t ^ ((k : ℝ) - d) ∧ |q z p| ≤ D * t ^ ((k : ℝ) - d)) →
    (∀ᵐ y ∂(volume : Measure Phys).restrict Y,
      V.WeakDerivativeOn O (fun x => u (x,y)) (fun x => v (x,y)) ∧
      (∀ (a b : ColumnSpace' S n),
        ContDiffOn ℝ ∞ (fun x => (⟪a, spectatorMul' S n (m (x,y)) b⟫_ℂ).re) O) ∧
      (∀ x ∈ O, ∀ (a b : ColumnSpace' S n), (⟪a, spectatorMul' S n (q (x,y)) b⟫_ℂ).re =
        fderiv ℝ (fun z => (⟪a, spectatorMul' S n (m (z,y)) b⟫_ℂ).re) x (V.generatorMap x))) →
    let f := fun z => spectatorMul' S n (m z) (u z)
    let g := fun z => spectatorMul' S n (m z) (v z) + spectatorMul' S n (q z) (u z)
    (MemLp f 2 μ ∧ t ^ (-(3 : ℝ)) * (∫ z, ‖f z‖ ^ 2 ∂μ) ≤ ((D * B) * t ^ ((k : ℝ) - ε)) ^ 2) ∧
    (MemLp g 2 μ ∧ t ^ (-(3 : ℝ)) * (∫ z, ‖g z‖ ^ 2 ∂μ) ≤
      ((2 * (D * B)) * t ^ ((k : ℝ) - ε)) ^ 2) ∧
    (∀ᵐ y ∂(volume : Measure Phys).restrict Y,
      V.WeakDerivativeOn O (fun x => f (x,y)) (fun x => g (x,y)))

end ThermalCrystals.Ground.ColumnEngine
