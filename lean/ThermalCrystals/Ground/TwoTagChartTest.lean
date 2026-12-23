module

public import ThermalCrystals.Ground.ProductChartMultiplier

/-! # Squared tests with separate cutoffs in the two finite tag coordinates -/

@[expose] public noncomputable section
open MeasureTheory Set Topology
open scoped ContDiff
namespace ThermalCrystals.Ground.ColumnRegularity

/-- The physical Cartesian decomposition of the two-tag chart, in tag order. -/
abbrev jointTagCoords : Euclid 6 ≃L[ℝ] Phys × Phys :=
  EuclideanSpace.finAddEquivProd (n := 3) (m := 3)

/-- The two tag masks act on their respective physical coordinates. -/
def jointTagCutoff (χ η : Phys → ℝ) (z : Euclid 6) : ℝ :=
  χ (jointTagCoords z).1 * η (jointTagCoords z).2

theorem jointTagCutoff_support (χ η : Phys → ℝ) :
    tsupport (jointTagCutoff χ η) ⊆ jointTagCoords ⁻¹' (tsupport χ ×ˢ tsupport η) := by
  apply closure_minimal _ ((isClosed_tsupport χ).prod (isClosed_tsupport η) |>.preimage jointTagCoords.continuous)
  intro z hz
  change χ (jointTagCoords z).1 * η (jointTagCoords z).2 ≠ 0 at hz
  exact ⟨subset_tsupport _ (left_ne_zero_of_mul hz),subset_tsupport _ (right_ne_zero_of_mul hz)⟩

end ThermalCrystals.Ground.ColumnRegularity
