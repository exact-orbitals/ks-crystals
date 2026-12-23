module

public import ThermalCrystals.Ground.WeakEquationRestriction
public import ThermalCrystals.Ground.TwoHoleLiftForms

/-! # A real multiplier bounded on the support of a vector

The product of a vector of `L²` with a measurable real function that is bounded on its support is
again a vector of `L²`.
-/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open Interacting Transport

/-- If a measurable real function `a` is bounded by `B` on the support of `Θ`, the product `a Θ`
is a vector of the two-column space. -/
theorem exists_multiplier_vector {S : Lattice} {n : ℕ} (a : TwoColumnIndex n → ℝ)
    (ha : Measurable a) (Θ : ColumnSpace' S n) {B : ℝ}
    (hB : ∀ᵐ p ∂twoTagColumnMeasure S n, Θ p ≠ 0 → |a p| ≤ B) :
    ∃ t : ColumnSpace' S n, t =ᵐ[twoTagColumnMeasure S n] fun p => (a p : ℂ) * Θ p := by
  set B' := max B 0
  have hB' : 0 ≤ B' := le_max_right _ _
  let m : TwoColumnIndex n → ℝ := fun p => clampAbs B' (a p)
  have hm : Measurable m := measurable_const.max (measurable_const.min ha)
  have hmB : ∀ p, |m p| ≤ B' := fun p => abs_clampAbs_le hB' _
  refine ⟨spectatorMul' S n m Θ, ?_⟩
  filter_upwards [spectatorMul'_coe hm hmB Θ, hB] with p hp hb
  rw [hp]
  by_cases h0 : Θ p = 0
  · rw [h0, mul_zero, mul_zero]
  · have e : m p = a p := clampAbs_of_abs_le ((hb h0).trans (le_max_left _ _))
    rw [e]

end ThermalCrystals.Ground
