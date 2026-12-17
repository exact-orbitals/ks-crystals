import ThermalCrystals.Ground.ColdLowerForm
import ThermalCrystals.Ground.LiftBoxCut

/-! # Restrict a form column to a smaller X window -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity

variable {Q H : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {I : Q →L[ℝ] H}

/-- Narrow a form witness by the scalar X cutoff at any order. -/
theorem LowerColumn.narrow {n p : ℕ} {θ : Cutoff n} {η : Cutoff 3}
    {f : Space n × Phys → H} {b : List (Fin n) → ℝ}
    (h : LowerColumn I (m1_box θ η f) b p) (ξ : Cutoff n)
    (flat : ∀ x ∈ tsupport (⇑ξ), θ x = 1) :
    LowerColumn I (m1_box ξ η f) (orderedCutCost p ξ b) p := by
  obtain ⟨u, value, paid⟩ := h
  refine ⟨cutColumn ξ u, ?_, orderedCutRows ξ paid⟩
  rw [cutColumn_compLp, value]
  unfold m1_box
  exact cutColumn_plateau ξ θ flat _

end ThermalCrystals.Ground.ColdGain
