module

public import ThermalCrystals.FlowTorus

/-! The linear change between Cartesian and reduced coordinates of a lattice, as a continuous
linear equivalence. -/

open Filter Topology Function ContinuousLinearMap
open scoped ContDiff

@[expose] public noncomputable section

namespace ThermalCrystals.Flow

/-- The linear map `x ↦ A⁻¹ x` from Cartesian to reduced coordinates. -/
def cartesianCoordinates (S : Lattice) : Phys ≃L[ℝ] CoordVector :=
  (show Phys ≃ₗ[ℝ] CoordVector from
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
