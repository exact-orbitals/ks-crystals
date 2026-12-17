import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphBox
import ThermalCrystals.Ground.HilbertSobolevCutoff

/-! # Cartesian X columns after localizing a wider first lift -/

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff

namespace ThermalCrystals.Ground.LiftRegularity
open private jetColumn_gradient from ThermalCrystals.Ground.LiftPhysicalDriftSource
open private swap_lp from ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphSlices

variable {n p q : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Pointwise observation of a map on the two successive L² fibres.
Only the outer and inner null sets of the given column are used. -/
theorem topZero_double_map_ae (A : H →L[ℝ] H) (u : Column n (Column 3 H)) :
    let L := A.compLpL 2 (volume : Measure Phys)
    ∀ᵐ x ∂(volume : Measure (Space n)), ∀ᵐ y ∂(volume : Measure Phys),
      L.compLpL 2 volume u x y = A (u x y) := by
  intro L
  filter_upwards [L.coeFn_compLpL u] with x hx
  change L.compLpL 2 volume u x = L (u x) at hx
  rw [hx]
  exact A.coeFn_compLpL (u x)

end ThermalCrystals.Ground.LiftRegularity
