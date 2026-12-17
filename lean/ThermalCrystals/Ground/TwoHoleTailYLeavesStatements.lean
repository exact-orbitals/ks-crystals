import ThermalCrystals.Ground.PartialWaveRadialGradientBase

/-!
# Mathlib-level leaves for the y-words of the 2B (`twoHole_conormal_tail_2B_statement`) tail

The y-words `D_y^β` (β ≤ 2) of the two-hole tail column are built by difference quotients in
the transverse variable: a uniform `L²` bound on the difference quotients of a cut-off column
(from Lemma E applied to the difference-quotient equation) gives the weak y-derivative, and a
weak derivative bounds the difference quotients of the next order. These two leaves are the
Hilbert-valued, one-direction forms of both facts on `ℝⁿ`.

* `DifferenceQuotientLimit`: uniformly bounded difference quotients in direction `j` give a weak derivative in
  `L²` with the same bound.
* `DifferenceQuotientBound`: an `L²` weak derivative in direction `j` bounds every difference quotient in that
  direction.
-/

noncomputable section

open MeasureTheory
open scoped ContDiff

namespace ThermalCrystals.Ground

universe u

/-- **`DifferenceQuotientLimit`: bounded difference quotients give a weak derivative.** If the difference
quotients of `u ∈ L²(ℝⁿ; B)` in direction `j` have `L²` mass at most `M` for every step
`0 < |h| ≤ 1`, then `u` has a weak derivative `g ∈ L²(ℝⁿ; B)` in direction `j` with
`∫ ‖g‖² ≤ M`. -/
def differenceQuotientLimit_diffQuot_weakDeriv_statement : Prop :=
  ∀ (B : Type u) [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    [TopologicalSpace.SeparableSpace B] (n : ℕ)
    (u : Lp B 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) (j : Fin n) (M : ℝ),
    (∀ h : ℝ, h ≠ 0 → |h| ≤ 1 →
      ∫ x, ‖h⁻¹ • (u (x + h • EuclideanSpace.single j 1) - u x)‖^2 ≤ M) →
    ∃ g : Lp B 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
      (∫ x, ‖g x‖^2) ≤ M ∧
      ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        ∫ x, fderiv ℝ φ x (EuclideanSpace.single j 1) • u x = -∫ x, φ x • g x

/-- **`DifferenceQuotientBound`: a weak derivative bounds the difference quotients.** If `g ∈ L²(ℝⁿ; B)` is the
weak derivative of `u ∈ L²(ℝⁿ; B)` in direction `j`, then every difference quotient of `u` in
direction `j` has `L²` mass at most `∫ ‖g‖²`. -/
def differenceQuotientBound_weakDeriv_diffQuot_statement : Prop :=
  ∀ (B : Type u) [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    [TopologicalSpace.SeparableSpace B] (n : ℕ)
    (u g : Lp B 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) (j : Fin n),
    (∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, fderiv ℝ φ x (EuclideanSpace.single j 1) • u x = -∫ x, φ x • g x) →
    ∀ h : ℝ, h ≠ 0 →
      ∫ x, ‖h⁻¹ • (u (x + h • EuclideanSpace.single j 1) - u x)‖^2 ≤ ∫ x, ‖g x‖^2

end ThermalCrystals.Ground
