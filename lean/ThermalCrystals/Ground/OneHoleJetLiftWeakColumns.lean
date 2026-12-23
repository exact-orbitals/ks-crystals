module

public import ThermalCrystals.Ground.LiftDriftSource
public import ThermalCrystals.Ground.LiftEnergyTests

/-! First and second weak derivative estimates and difference quotients for Hilbert-valued columns.
-/

@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The sum of the squared norms of the first weak derivatives. -/
def OneHoleGradient (u : Column 3 H) (B : ℝ) : Prop :=
  ∃ g : Fin 3 → Column 3 H, HasHilbertWeakGradientN u (fun i => g i) ∧
    ∀ i, ‖g i‖ ≤ B

end ThermalCrystals.Ground.LiftRegularity
