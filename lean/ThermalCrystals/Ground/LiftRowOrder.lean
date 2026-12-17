import ThermalCrystals.Ground.LiftRowBounds

/-! # Transporting ordered row bounds

A change of the displayed column, a lower order or a larger cost
preserves the same family of weak derivatives.
-/

noncomputable section
set_option autoImplicit false

namespace ThermalCrystals.Ground.LiftRegularity.TopZeroHasRows

variable {n p q : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u v : Column n H} {a b : List (Fin n) → ℝ}

theorem of_eq (same : u = v) (rows : TopZeroHasRows p v a) : TopZeroHasRows p u a :=
  same.symm ▸ rows

theorem mono_order (rows : TopZeroHasRows p u a) (h : q ≤ p) : TopZeroHasRows q u a := by
  obtain ⟨U, root, edge, bound⟩ := rows
  exact ⟨U, root, fun w hw => edge w (hw.trans_le h), fun w hw => bound w (hw.trans h)⟩

theorem mono_cost (rows : TopZeroHasRows p u a) (h : ∀ w, w.length ≤ p → a w ≤ b w) :
    TopZeroHasRows p u b := by
  obtain ⟨U, root, edge, bound⟩ := rows
  exact ⟨U, root, edge, fun w hw => (bound w hw).trans (h w hw)⟩

end ThermalCrystals.Ground.LiftRegularity.TopZeroHasRows
