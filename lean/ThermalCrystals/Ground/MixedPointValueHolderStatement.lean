import ThermalCrystals.Ground.SobolevTraceMixedTrace

/-!
# Joint Hölder-1/2 bound for the point value of a mixed jet (statement)

A generic leaf for the Theorem J bounds (B′). On `ℝⁿ × ℝᵐ`, a mixed jet
`IsMixedSobolevJet a b J` (`SobolevTraceMixed.lean`) at the borderline orders `2a = n + 1` and
`2b = m + 1` has a jointly continuous point value `mixedPointValue J` (D4 `mixed_pointValue`,
which needs only `n < 2a`, `m < 2b`). The statement below asks for its joint Hölder-1/2 modulus,
with a constant depending on `n, m, a, b` only:

`‖P(X, y) − P(X', y')‖² ≤ C (‖X − X'‖ + ‖y − y'‖) ‖J‖²_{H_X^a H_y^b}`.

Route: the `y`-increment at fixed `X` is A2 (`jet_holder`, `2b = m + 1`) for the trace jet of
`mixedTrace_isHilbertSobolevJet` with D3 (`mixed_trace`) for its norm; the `X`-increment at fixed
`y` is A1 (`jet_embedding`, `m < 2b`) for the difference of the trace jets at `X` and `X'`, whose
`H_y^b` norm is controlled by A2 for the curried `X`-jets of D2 (`mixed_curry`, `2a = n + 1`),
one `y`-level at a time.

A jet of higher orders is a jet of these orders with a smaller mixed norm, so the borderline form
serves every `2a ≥ n + 1`, `2b ≥ m + 1` with `n + 1`, `m + 1` even.
-/

noncomputable section
open MeasureTheory

universe u

namespace ThermalCrystals.Ground

/-- **Joint Hölder-1/2 modulus of the mixed point value** (generic leaf). For `2a = n + 1` and
`2b = m + 1` there is `C ≥ 0` such that for every complete inner-product space `K` and every
mixed jet `J` of orders `(a, b)` on `ℝⁿ × ℝᵐ`, the point value satisfies
`‖P(X, y) − P(X', y')‖² ≤ C (‖X − X'‖ + ‖y − y'‖) ‖J‖²_{H_X^a H_y^b}` at all points. -/
def mixed_pointValue_holder_statement : Prop :=
  ∀ (n m a b : ℕ), 2 * a = n + 1 → 2 * b = m + 1 → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [InnerProductSpace ℝ K]
      [IsScalarTower ℝ ℂ K] [CompleteSpace K]
      (J : List (Fin n) → List (Fin m) →
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → K),
      IsMixedSobolevJet a b J →
        ∀ (X X' : EuclideanSpace ℝ (Fin n)) (y y' : EuclideanSpace ℝ (Fin m)),
          ‖mixedPointValue J X y - mixedPointValue J X' y'‖ ^ 2 ≤
            C * (‖X - X'‖ + ‖y - y'‖) * mixedJetNormSq J a b

end ThermalCrystals.Ground
