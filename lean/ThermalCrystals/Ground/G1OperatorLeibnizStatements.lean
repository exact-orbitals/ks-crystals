import ThermalCrystals.Ground.GenericConormalFormSource

/-! # Matrix-tested operator Leibniz for a single G1 conormal row -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff InnerProductSpace

universe u v

namespace ThermalCrystals.Ground.ColumnEngine

/-- On separable physical fibres the tested matrix hypotheses themselves
supply all three needed product measurabilities. There is still no
operator-valued measurability or differentiability requirement. -/
def g1_conormal_operator_product_statement : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {K : Type v} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [TopologicalSpace.SeparableSpace K]
    {V : ConormalGenerator} {U : Set Phys}, IsOpen U →
    ∀ {u v : Phys → H}, V.WeakDerivativeOn U u v →
    LocallyIntegrableOn u U volume → LocallyIntegrableOn v U volume →
    ∀ (T G : Phys → H →L[ℝ] K),
    (∀ (a : K) (b : H), ContDiffOn ℝ ∞ (fun x => (⟪a, T x b⟫_ℂ).re) U) →
    (∀ x ∈ U, ∀ (a : K) (b : H), (⟪a, G x b⟫_ℂ).re =
      fderiv ℝ (fun y => (⟪a, T y b⟫_ℂ).re) x (V.generatorMap x)) →
    (∀ C : Set Phys, IsCompact C → C ⊆ U →
      ∃ A B : ℝ, ∀ x ∈ C, ‖T x‖ ≤ A ∧ ‖G x‖ ≤ B) →
    V.WeakDerivativeOn U (fun x => T x (u x)) (fun x => T x (v x) + G x (u x))

end ThermalCrystals.Ground.ColumnEngine
