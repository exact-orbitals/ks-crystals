import ThermalCrystals.Ground.TwoHoleTailYQuotientLimit

/-! Kinetic-only bounds shared by the physical root and the plain quotient. -/

noncomputable section

open MeasureTheory
open scoped ENNReal ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

local notation "μ" => (volume : Measure Phys)
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

section slices

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
local notation "H" => Lp K 2 μ

/-- The one-axis slice statement uses only two kinetic L² columns. -/
def HasSliceAxisDerivative (j : Fin 3) (u d : Lp H 2 μ) : Prop :=
  ∀ᵐ x ∂μ, ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∫ y, fderiv ℝ φ y (EuclideanSpace.single j 1) • u x y = -∫ y, φ y • d x y

/-- A weak y-axis derivative pays the plain difference quotient, uniformly in the step. -/
theorem yQuot_mass_le_of_axis {j : Fin 3} (u d : Lp H 2 μ)
    [CompleteSpace K] [TopologicalSpace.SeparableSpace K] (hw : HasSliceAxisDerivative j u d)
    (t : ℝ) (ht : t ≠ 0) :
    ∫ x, ‖yQuot j t (u x)‖ ^ 2 ≤ ∫ x, ‖d x‖ ^ 2 := by
  unfold HasSliceAxisDerivative at hw
  simpa only [yQuot_apply] using slice_diffQuot_le u d j hw t ht

end slices

section bridge

variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℂ B]

end bridge

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain
