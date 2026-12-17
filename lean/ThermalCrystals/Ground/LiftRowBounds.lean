import ThermalCrystals.Ground.LiftGraphTransport

/-! # Bounds from the first two levels of a weak jet

The value and its first derivatives inherit the same bounds for any
representative of the root. No choice of higher rows needs to escape.
-/

noncomputable section
set_option autoImplicit false

namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A column together with a bound at every ordered X word up to p.
The bound may depend on the word but is fixed before choosing the rows. -/
def TopZeroHasRows (p : ℕ) (f : Column n H) (cost : List (Fin n) → ℝ) : Prop :=
  ∃ V : List (Fin n) → Column n H, V [] = f ∧
    (∀ b, b.length < p → HasHilbertWeakGradientN (V b) (fun j => V (j :: b))) ∧
    ∀ b, b.length ≤ p → ‖V b‖ ≤ cost b

end ThermalCrystals.Ground.LiftRegularity
