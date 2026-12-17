import ThermalCrystals.Ground.SobolevTraceMixed

/-! # Fubini interfaces for building mixed jets from weak slice derivatives -/

noncomputable section

open MeasureTheory

universe u

namespace ThermalCrystals.Ground

local notation:max "Euc" n:max => EuclideanSpace ℝ (Fin n)

/-- A weak derivative on almost every `X`-slice is a weak derivative on the product. -/
def mixedWeakGradientX_of_slices_statement : Prop :=
  ∀ {n m : ℕ} {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : Euc n × Euc m → H} {g : Fin n → Euc n × Euc m → H},
    LocallyIntegrable f volume → (∀ j, LocallyIntegrable (g j) volume) →
    (∀ᵐ y ∂(volume : Measure (Euc m)),
      HasHilbertWeakGradientN (fun x => f (x, y)) (fun j x => g j (x, y))) →
    HasMixedWeakGradientX f g

/-- A weak derivative on almost every `y`-slice is a weak derivative on the product. -/
def mixedWeakGradientY_of_slices_statement : Prop :=
  ∀ {n m : ℕ} {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : Euc n × Euc m → H} {g : Fin m → Euc n × Euc m → H},
    LocallyIntegrable f volume → (∀ j, LocallyIntegrable (g j) volume) →
    (∀ᵐ x ∂(volume : Measure (Euc n)),
      HasHilbertWeakGradientN (fun y => f (x, y)) (fun j y => g j (x, y))) →
    HasMixedWeakGradientY f g

end ThermalCrystals.Ground
