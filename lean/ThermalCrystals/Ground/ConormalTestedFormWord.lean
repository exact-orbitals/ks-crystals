module

public import ThermalCrystals.Ground.ConormalFormWord

/-! # Testing ordered coefficient derivatives from only the primitive chart jets -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff ENNReal
namespace ThermalCrystals.Ground.ColumnRegularity

/-- Every ordered conormal derivative of the zero scalar form vanishes. -/
theorem conormalScalarWord_zero (word : List ConormalGenerator) : conormalScalarWord word (fun _ => 0) = fun _ => 0 := by
  induction word with
  | nil => rfl
  | cons v w ih => funext x;simp [conormalScalarWord,ih]

end ThermalCrystals.Ground.ColumnRegularity
