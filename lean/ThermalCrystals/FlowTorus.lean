module

public import ThermalCrystals.SupercellGeometry
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.MeasureTheory.Function.Jacobian
public import ThermalCrystals.CellCoordinates

/-! The quotient map from reduced coordinates to the cell `(ℝ/ℤ)³`. -/

open Set Function Filter Topology ContinuousLinearMap MeasureTheory
open scoped ContDiff ENNReal

@[expose] public noncomputable section

namespace ThermalCrystals.Flow

theorem toCell_add_int (x : CoordVector) (m : Fin 3 → ℤ) :
    toCell (x + intVector m) = toCell x := by
  funext i
  have h : ((m i : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨m i, by simp⟩
  change ((x i + (m i : ℝ) : ℝ) : UnitAddCircle) = _
  rw [AddCircle.coe_add, h, add_zero]
  rfl

theorem exists_intShift_of_toCell_eq {x y : CoordVector} (h : toCell x = toCell y) :
    ∃ m : Fin 3 → ℤ, x = y + intVector m := by
  have hh (i : Fin 3) : ∃ n : ℤ, (n : ℝ) = x i - y i := by
    have he : (x i : UnitAddCircle) = (y i : UnitAddCircle) := congrFun h i
    have hz : ((x i - y i : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, he, sub_self]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz
    exact ⟨n, by simpa using hn⟩
  choose m hm using hh
  refine ⟨m, ?_⟩
  funext i
  change x i = y i + (m i : ℝ)
  rw [hm]
  ring

end ThermalCrystals.Flow
