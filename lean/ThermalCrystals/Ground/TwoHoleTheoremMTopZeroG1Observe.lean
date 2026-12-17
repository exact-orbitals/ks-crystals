import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroG1Rows
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroG1Chart
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroG1Combine
import ThermalCrystals.Ground.PhysicalSecondTagIMS
import ThermalCrystals.Ground.GenericTwoTagExteriorEnergy

/-! # Ordered weak readouts and a cell-independent IMS cost -/

noncomputable section
open MeasureTheory Set Metric Filter

namespace ThermalCrystals.Ground
open AxisBootstrap LiftRegularity PhysicalBoundary GateKinetic

variable {d n p q : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The operator cost is independent of the number of spectators and
the supercell length. The physical width is exactly 2δ divided by l. -/
def topZeroIMSCost (Λ : Lattice) (δ : ℝ) : ℝ :=
  Real.sqrt ((1/2 : ℝ) * (twoHoleSmoothColumnCost.choose * ‖toCoordCLM Λ‖^2 / (2*δ)^2))

theorem topZero_ims_norm (Λ : Lattice) (l : ℕ) (hl : 1 ≤ l) (k : ℕ) (X Y : Cell)
    {δ : ℝ} (hδ : 0 < δ) :
    let S := Λ.supercell l hl
    let E := spectatorIMSMap S (twoHoleSmoothFirstDerivatives S k X Y (2*δ / (l:ℝ)))
    ‖E.compLpL 2 (volume : Measure Phys)‖ ≤ topZeroIMSCost Λ δ := by
  intro S E
  refine E.norm_compLpL_le.trans (ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) ?_)
  intro v
  have h := twoHoleSmoothColumnCost.choose_spec.2 Λ l hl k X Y (2*δ / (l:ℝ)) (by positivity) v
  have hl' : (l:ℝ) ≠ 0 := by positivity
  rw [show (l:ℝ) * (2*δ / (l:ℝ)) = 2*δ by field_simp] at h
  have bound : ‖E v‖^2 ≤
      ((1/2 : ℝ) * (twoHoleSmoothColumnCost.choose * ‖toCoordCLM Λ‖^2 / (2*δ)^2)) * ‖v‖^2 := by
    dsimp only [E]
    rw [spectatorIMSMap_norm_sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  have sq := Real.sqrt_le_sqrt bound
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul' _ (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _)] at sq
  exact sq

end ThermalCrystals.Ground
