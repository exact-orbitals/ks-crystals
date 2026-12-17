import ThermalCrystals.FlowTorus

/-! Constant linear change of basis between physical and reduced flow coordinates. -/

open Filter Topology Function ContinuousLinearMap
open scoped ContDiff

noncomputable section

namespace ThermalCrystals.Flow

/-- The physical-to-reduced linear coordinate change of the selected supercell. -/
def physicalCoordinates (S : Lattice) : Phys ≃L[ℝ] Reduced :=
  (show Phys ≃ₗ[ℝ] Reduced from
    { toFun := toCoord S
      invFun := fromCoord S
      left_inv := fromCoord_toCoord S
      right_inv := toCoord_fromCoord S
      map_add' := by
        intro x y
        change S.A⁻¹.mulVec ((fun j => x j) + fun j => y j) = _
        rw [Matrix.mulVec_add]
        rfl
      map_smul' := by
        intro r x
        change S.A⁻¹.mulVec (r • (fun j => x j)) = r • S.A⁻¹.mulVec (fun j => x j)
        rw [Matrix.mulVec_smul] }).toContinuousLinearEquiv

end ThermalCrystals.Flow
