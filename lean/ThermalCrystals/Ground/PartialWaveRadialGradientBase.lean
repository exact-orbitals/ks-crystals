module

public import ThermalCrystals.Ground.ColumnHardy

/-! # Hilbert-valued weak gradients in the lifted Euclidean dimension -/

@[expose] public noncomputable section
open MeasureTheory
open scoped ContDiff
namespace ThermalCrystals.Ground

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The all-directions Bochner weak gradient in an arbitrary Euclidean dimension.
In dimension three this is the defining identity of the column weak gradient. -/
def HasHilbertWeakGradientN (f : EuclideanSpace ℝ (Fin n) → H)
    (g : Fin n → EuclideanSpace ℝ (Fin n) → H) : Prop :=
  ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∀ v : EuclideanSpace ℝ (Fin n),
      ∫ x, (fderiv ℝ φ x v) • f x = -∫ x, φ x • ∑ j, v j • g j x

/-- The weak gradient tested against smooth functions supported away from the origin. -/
def HasHilbertWeakGradientOffZeroN (f : EuclideanSpace ℝ (Fin n) → H)
    (g : Fin n → EuclideanSpace ℝ (Fin n) → H) : Prop :=
  ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    0 ∉ tsupport φ → ∀ v : EuclideanSpace ℝ (Fin n),
      ∫ x, (fderiv ℝ φ x v) • f x = -∫ x, φ x • ∑ j, v j • g j x

theorem hasHilbertWeakGradientN_three_iff {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {f : Phys → K} {g : Fin 3 → Phys → K} :
    HasHilbertWeakGradientN f g ↔ HasHilbertWeakGradient f g := Iff.rfl

end ThermalCrystals.Ground
