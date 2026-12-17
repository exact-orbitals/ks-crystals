import ThermalCrystals.Ground.TwoHoleTailPhysicalQuotientRow

/-! Restrict a coefficient to the surviving tests without changing
any of the x-word source terms tested through J. -/

noncomputable section

namespace ThermalCrystals.Ground.ColumnEngine

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {U : Set Phys}

/-- Precompose only the test argument. The norm of P here is used for
fixed-cell membership, never for the uniform jet constant. -/
def physicalTestCrop (P : F →L[ℂ] F) (G : ConormalChartForm F U) :
    ConormalChartForm F U where
  val x := (G.val x).comp P
  smooth f w := G.smooth (P f) w
  bound m := by
    obtain ⟨C, nn, jet⟩ := G.bound m
    refine ⟨C * ‖P‖, mul_nonneg nn (norm_nonneg _), ?_⟩
    intro i hi x hx f w
    refine (jet i hi x hx (P f) w).trans ?_
    rw [mul_assoc C ‖P‖ ‖f‖]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (P.le_opNorm f) nn) (norm_nonneg _)

variable [CompleteSpace F] [TopologicalSpace.SeparableSpace F]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]

end ThermalCrystals.Ground.ColumnEngine
