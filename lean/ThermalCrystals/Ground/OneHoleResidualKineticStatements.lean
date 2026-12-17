import ThermalCrystals.Ground.OneHoleResidualMaskBounds

/-! # The localized kinetic input for the one-hole mask commutator -/

noncomputable section

open scoped ENNReal

namespace ThermalCrystals.Ground

open PhysicalBoundary Transport

/-- The localized spectator kinetic energy on the wider trace with mask width `δ/4`.
The fixed physical window contains the transition slots of the target mask at width `δ`.
The bound and threshold are uniform over ground ensembles and harmonic components. -/
def oneHole_uniform_residual_local_kinetic_statement : Prop :=
  ∀ {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (ρ_c Z δ : ℝ),
    OneHoleCentre M c ρ_c Z → 0 < δ → ∀ k : ℕ,
      ∃ (C : ℝ) (L₀ : ℕ), 0 ≤ C ∧
        ∀ l (hl : 1 ≤ l), L₀ ≤ l →
          ∀ (E : GroundCell M l hl) (a : Fin (2 * k + 1)),
            let S := Λ.supercell l hl
            let W := radialCoreBall S c (s3aBoxConst Λ * (2 * δ))
            let z := oneHoleMaskedTrace E c Z (δ / 4) k a
            columnKineticBudget S W z ≤ ENNReal.ofReal C

end ThermalCrystals.Ground
