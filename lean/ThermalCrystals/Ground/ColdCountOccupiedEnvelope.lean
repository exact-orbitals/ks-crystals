import ThermalCrystals.Ground.ColdCountPreparedBudget

/-! # The calibrated kinetic price per unit of accepted mass -/

noncomputable section
open MeasureTheory
namespace ThermalCrystals.Ground
open PhysicalBoundary BlobBudget RadialCountGate
variable {Λ : Lattice} {W : ℝ}

/-- The uniform cost of occupied trial rows holds at every input level with the
same cap constant. The calibrated window has strictly positive canonical gate mass,
so the existing geometric estimate can be divided by that mass before inserting
the actual ground level. -/
theorem ground_occupied_envelope (d : CalibratedData W) :
    ∃ C : ℝ → ℝ, (∀ A, 0 ≤ C A) ∧
      ∀ {M : NeutralMotif Λ} {β : ℝ} (w : CalibratedWindow d M β),
      (1/2:ℝ) * (∑ j : Fin 3, w.occupiedBound j) ≤ C w.D.A * w.D.K^2 / w.D.r^2 := by
  obtain ⟨C, estimate⟩ := calibrated_blob_kinetic (Λ := Λ) d
  refine ⟨fun A => max (C A) 0, fun _ => le_max_right _ _, ?_⟩
  intro M β w
  have priced : (1/2:ℝ) * (∑ j : Fin 3, w.occupiedBound j) * w.D.p ≤
      C w.D.A * w.D.K^2 / w.D.r^2 * w.D.p := estimate w
  exact ((le_of_mul_le_mul_right priced w.p_pos)).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) (sq_nonneg _))

end ThermalCrystals.Ground
