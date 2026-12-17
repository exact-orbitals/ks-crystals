import ThermalCrystals.Ground.TwoHoleTailYWordRow

/-!
# The y-sources read the y-form only at the test vector

`yquotient_word_row` gives the quotient row with the literal y-form
`yQuotientChartForm ho Fm c S S'`. On the physical chart that form keeps the cutoff Leibniz terms
of the shift away from tests where the shift cutoff is flat, so its jets are not uniform in the
step. The y-sources only read the y-form at the test vector `a`: `term_congr_test` shows that any
chart form `Gy'` that agrees with it at `a` (in every second argument and at every point) gives the
same sources.
-/

noncomputable section
open MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine

variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [TopologicalSpace.SeparableSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]

namespace ConormalChartColumns

/-- A source term reads the chart form only at the test vector. -/
theorem term_congr_test {E : Q →L[ℂ] H} {N : ℕ} (C : ConormalChartColumns E N) {U : Set Phys}
    (F F' : ConormalChartForm Q U) (Z : ℝ) (a : Q) (agree : ∀ y b, F.val y a b = F'.val y a b)
    (s : ConormalWordSource) (φ : Phys → ℝ) :
    C.term F Z s φ a = C.term F' Z s φ a := by
  rcases s with ⟨k0, kind, col⟩
  cases kind with
  | tag => rfl
  | pole => rfl
  | coefficient w => simp only [ConormalChartColumns.term, conormalWordFormPair, agree]

/-- The sum form of `term_congr_test`. -/
theorem sum_term_congr_test {E : Q →L[ℂ] H} {N : ℕ} (C : ConormalChartColumns E N) {U : Set Phys}
    (F F' : ConormalChartForm Q U) (Z : ℝ) (a : Q) (agree : ∀ y b, F.val y a b = F'.val y a b)
    (ws : List ConormalWordSource) (φ : Phys → ℝ) :
    (ws.map fun s => C.term F Z s φ a).sum = (ws.map fun s => C.term F' Z s φ a).sum :=
  congrArg List.sum (List.map_congr_left fun s _ => C.term_congr_test F F' Z a agree s φ)

end ConormalChartColumns

end ThermalCrystals.Ground.ColumnEngine
