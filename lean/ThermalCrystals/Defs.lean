module

public import ThermalCrystals.MainDefinitions

/-!
# Measures and function spaces on the cell

Basic instances for the reduced coordinates of `MainDefinitions`, smooth functions on the cell, and
the grid of quasi-momenta. -/

open MeasureTheory Filter Topology Complex
open scoped ContDiff ENNReal

@[expose] public noncomputable section

namespace ThermalCrystals

instance : IsProbabilityMeasure μcell := by unfold μcell; infer_instance

instance : μcell.IsAddHaarMeasure := by unfold μcell; infer_instance

instance : μcell.IsOpenPosMeasure := by unfold μcell; infer_instance

/-- The reflection `θ ↦ -θ` preserves the Haar measure. -/
instance : μcell.IsNegInvariant := ⟨(measurePreserving_pi (fun _ : Fin 3 => AddCircle.haarAddCircle)
  (fun _ => AddCircle.haarAddCircle) (fun _ => Measure.measurePreserving_neg
    (AddCircle.haarAddCircle : Measure UnitAddCircle))).map_eq⟩

/-- `Lp` spaces with exponent 3 and 4 are normed spaces. -/
instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The Euclidean space `ℝⁿ`. -/
abbrev Euclid (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A vector of reduced coordinates. -/
abbrev CoordVector := Fin 3 → ℝ

/-- The index of a Fourier mode on the cell. -/
abbrev FourierMode := Fin 3 → ℤ

/-- A cell function is smooth when its periodic lift in reduced coordinates is `C^∞`.
The index is `∞` (smooth), not `ω` (analytic). -/
def IsSmoothCell {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β] (f : Cell → β) : Prop :=
  ContDiff ℝ ∞ fun y : Fin 3 → ℝ => f fun i => ((y i : ℝ) : UnitAddCircle)

/-- Γ-centred grid of `G³` reduced quasi-momenta `j / G`, `j ∈ {0, …, G−1}³`, each of weight
`G⁻³`. It contains `κ = 0`. -/
def gridPoint (G : ℕ) (j : Fin 3 → Fin G) : Fin 3 → ℝ := fun i => ((j i : ℕ) : ℝ) / G

end ThermalCrystals
