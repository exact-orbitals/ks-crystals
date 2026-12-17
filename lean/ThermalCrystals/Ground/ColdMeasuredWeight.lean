import ThermalCrystals.Ground.LiftColumnFactor
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroG1Combine

/-! # The two observations of an ordered row

Only the inner localization loss needs a second reading of the state.
Keeping the observation separate also covers the wider X commutator.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity

local notation:max "obs" B:max => ContinuousLinearMap.compLpL 2 (volume : Measure Phys) B

/-- The observation contracts the selected reading W. The loss combines
W with the count reading V on the very same column u. -/
theorem measuredWeightRows {n p : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (W V T P N : H →L[ℝ] H) (c : ℝ) (hT : ‖T‖ ≤ 1)
    (factor : ∀ z : Column 3 H, (obs P) z = (obs T) ((obs W) z))
    (add : N = c • (W + V)) :
    (∀ (u : Column n (Column 3 H)) {a : List (Fin n) → ℝ},
      TopZeroHasRows p ((obs W).compLpL 2 volume u) a →
      TopZeroHasRows p ((obs P).compLpL 2 volume u) a) ∧
    (∀ (u : Column n (Column 3 H)) {a b : List (Fin n) → ℝ},
      TopZeroHasRows p ((obs W).compLpL 2 volume u) a →
      TopZeroHasRows p ((obs V).compLpL 2 volume u) b →
      TopZeroHasRows p ((obs N).compLpL 2 volume u) (fun v => |c| * (a v + b v))) := by
  constructor
  · intro u a wide
    rw [ColumnTransport.factor (obs W) (obs T) (obs P) factor u]
    have bound : ‖(obs T)‖ ≤ 1 := T.norm_compLpL_le.trans hT
    simpa only [one_mul] using topZero_rows_fiber (obs T) bound wide
  · intro u a b wide count
    simpa only [add, ContinuousLinearMap.smul_compLpL, ContinuousLinearMap.add_compLpL,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply] using
      topZero_rows_smul c (topZero_rows_add wide count)

end ThermalCrystals.Ground.ColdGain
