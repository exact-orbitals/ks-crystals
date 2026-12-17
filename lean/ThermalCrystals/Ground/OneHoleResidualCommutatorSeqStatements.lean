import ThermalCrystals.Ground.OneHoleResidualSourceStatements

/-! # Sequence estimate for the one-hole mask commutator -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace ThermalCrystals.Ground

open PhysicalBoundary

/-- The mask-commutator averages are integrable and uniformly bounded along positive
annular scales tending to zero. The radius, bound and cell threshold are uniform.
The sequence can depend on the cell, ground ensemble and harmonic component. -/
def oneHole_uniform_residual_commutator_seq_statement : Prop :=
  ∀ {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (ρ_c Z δ : ℝ),
    OneHoleCentre M c ρ_c Z → 0 < δ → ∀ k : ℕ,
      ∃ (R C : ℝ) (L₀ : ℕ), 0 < R ∧ R ≤ ρ_c ∧ 0 ≤ C ∧
        ∀ l (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl) (a : Fin (2 * k + 1)),
          ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
            ∀ j, ε j ∈ Set.Ioo 0 R ∧
              let source := oneHoleResidualGaugedSource Z k a (oneHoleResidualCommutatorColumn E c δ)
              let f := fun X => oneHoleResidualAnnularTest k (ε j) X • source X
              Integrable f volume ∧ ‖∫ X, f X‖ ≤ C

end ThermalCrystals.Ground
