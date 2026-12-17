import ThermalCrystals.Ground.LiftEnergyGraph

/-! # The weak X equation before localization -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped InnerProductSpace ContDiff

namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- This is the X-outer test after the y cutoff. Its form variable lies
in the varying y graph. The signed flux includes the y cutoff error,
the two radial pieces on the test and the differentiated form. -/
def M1ReceiverXTensor (I : F →L[ℝ] H) (A : F →L[ℝ] F) (Ω : Set (Space n))
    (w : energyGraph n I) (G : Column n H) (S : Column n F) : Prop :=
  ∀ (φ : Space n → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ z : F, let v := A (A z)
    inner ℝ (∫ x, φ x • energyTransverse I w x) v +
      (1 / 2 : ℝ) * ∑ i, inner ℝ
        (∫ x, fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) • energyGradient I i w x) (I v) =
      inner ℝ (∫ x, φ x • G x) (I (A z)) + inner ℝ (∫ x, φ x • S x) (A z)

end ThermalCrystals.Ground.LiftRegularity
