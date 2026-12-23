module

public import ThermalCrystals.OneModeDensityMatrix

/-! A linear factor is absorbed by half of an exponential. -/

open MeasureTheory Filter Set Topology Complex
open scoped ENNReal
@[expose] public noncomputable section
namespace ThermalCrystals.OneModeDensityMatrix
open DensityMatrix

lemma mul_exp_halved {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    t * Real.exp (-(β * t)) ≤ (2 / β) * Real.exp (-(β / 2 * t)) := by
  have hm : (β / 2 * t) * Real.exp (-(β / 2 * t)) ≤ 1 :=
    (Real.mul_exp_neg_le_exp_neg_one _).trans (by simp)
  calc
    t * Real.exp (-(β * t)) = (2 / β) * ((β / 2 * t) * Real.exp (-(β / 2 * t))) *
        Real.exp (-(β / 2 * t)) := by
      rw [mul_assoc (2 / β), mul_assoc (β / 2 * t), ← Real.exp_add]
      rw [show -(β / 2 * t) + -(β / 2 * t) = -(β * t) by ring]
      field_simp
    _ ≤ (2 / β) * 1 * Real.exp (-(β / 2 * t)) := by gcongr
    _ = _ := by ring

end ThermalCrystals.OneModeDensityMatrix
