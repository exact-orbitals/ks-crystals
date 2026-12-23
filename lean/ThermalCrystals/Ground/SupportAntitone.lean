module

public import ThermalCrystals.Ground.NormingExteriorForm

/-!
# Configurations outside two holes, for two radii

A configuration of the spectators outside two holes is also outside smaller holes about the same
centres.
-/

@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open Interacting SmoothMultiplier

/-- The configurations outside two holes of width `δ` are outside the holes of width `δ' ≤ δ`. -/
theorem twoHoleSupport_anti {c R : Cell} {δ δ' : ℝ} (h : δ' ≤ δ) (n : ℕ) :
    twoHoleSupport c R δ n ⊆ twoHoleSupport c R δ' n := fun _ hp i =>
  ⟨(mul_le_mul_of_nonneg_left h (by norm_num)).trans (hp i).1,
    (mul_le_mul_of_nonneg_left h (by norm_num)).trans (hp i).2⟩

end ThermalCrystals.Ground
