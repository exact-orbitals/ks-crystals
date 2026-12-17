import ThermalCrystals.Ground.G1RungTwoSlicedAssemblyStatements
import Mathlib.Algebra.Order.Floor.Ring

/-! # A single receiver envelope from a countable family of log windows -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace ThermalCrystals.Ground

/-- The top of the `n`th half-log window, indexed outward from the
largest permitted radius. -/
def g1HalfWindowTop (L : ℝ) (n : ℕ) : ℝ := L - n * Real.log 2

def g1HalfWindow (L : ℝ) (n : ℕ) : Set ℝ :=
  Icc (g1HalfWindowTop L (n+1)) (g1HalfWindowTop L n)

/-- The discrete costs may already aggregate all Euler and receiver
slots. Their summable joint budget gives one receiver envelope for
all half-log windows, not only the countable mesh. -/
def g1_rungTwo_window_envelope_statement : Prop :=
  ∀ {I : Type*} (L ε A : ℝ), 0 ≤ ε → 0 ≤ A →
    ∀ (f : I → ℝ → Phys → ℝ≥0∞) (cost : ℕ → Phys → ℝ≥0∞),
    (∀ n, Measurable (cost n)) →
    (∑' n, ∫⁻ y, cost n y) ≤ ENNReal.ofReal A →
    (∀ᵐ y : Phys, ∀ n i, (∫⁻ x in g1HalfWindow L n, f i x y) ≤
      ENNReal.ofReal (Real.exp (-2 * ε * g1HalfWindowTop L n)) * cost n y) →
    ∃ B : Phys → ℝ, Measurable B ∧ (∀ y, 0 ≤ B y) ∧ Integrable (fun y => B y ^ 2) ∧
      (∫ y, B y ^ 2) ≤ (2 * Real.exp (2 * ε * Real.log 2)) * A ∧
      (∀ᵐ y : Phys, ∀ i s, s ≤ L →
        (∫⁻ x in Icc (s - Real.log 2) s, f i x y) ≤
          ENNReal.ofReal ((B y * Real.exp (-ε * s)) ^ 2))

end ThermalCrystals.Ground
