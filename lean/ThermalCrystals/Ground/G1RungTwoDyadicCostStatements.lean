import ThermalCrystals.Ground.G1RungTwoWindowEnvelopeStatements

/-! # Rate margin for the discrete receiver costs -/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace ThermalCrystals.Ground

/-- A shell exponent `ε₀` strictly below the exported exponent `ε`
pays for the sum over all half-log windows. The input can be a sum of
the squared costs of the finitely many paid derivative slots. -/
def g1_rungTwo_dyadic_cost_statement : Prop :=
  ∀ (L ε₀ ε A : ℝ), ε₀ < ε → 0 ≤ A →
  ∀ cost : ℕ → Phys → ℝ≥0∞,
  (∀ n, (∫⁻ y, cost n y) ≤
    ENNReal.ofReal (A * Real.exp (-2 * ε₀ * g1HalfWindowTop L n))) →
  (∑' n, ∫⁻ y, ENNReal.ofReal (Real.exp (2 * ε * g1HalfWindowTop L n)) * cost n y) ≤
    ENNReal.ofReal (A * Real.exp (2 * (ε - ε₀) * L) /
      (1 - Real.exp (-2 * (ε - ε₀) * Real.log 2)))

end ThermalCrystals.Ground
