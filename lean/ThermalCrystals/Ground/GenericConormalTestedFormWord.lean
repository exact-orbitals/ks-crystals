import ThermalCrystals.Ground.GenericConormalFormWord

/-! # Testing ordered physical coefficient derivatives from only the primitive chart jets -/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff ENNReal
namespace ThermalCrystals.Ground.ColumnEngine

private theorem conormalScalarWord_zero (word : List ConormalGenerator) : conormalScalarWord word (fun _ => 0) = fun _ => 0 := by
  induction word with
  | nil => rfl
  | cons v w ih => funext x;simp [conormalScalarWord,ih]

end ThermalCrystals.Ground.ColumnEngine
