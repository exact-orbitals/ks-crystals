import ThermalCrystals.ContinuumTargetInverse
import ThermalCrystals.ContinuumTargetResidualInterface

/-! Direct continuum inverse for a positive physical H² target at a fixed
positive temperature, with the strong cubic remainder of that same potential. -/
noncomputable section
namespace ThermalCrystals.PhysicalBoundary

theorem direct_h2_residual_inverse (L : Lattice) {β : ℝ} (hβ : 0 < β) : H2ResidualInverse L β :=
  ContinuumTarget.h2_residual_inverse_of_continuous_solutions L hβ fun r g ⟨_,hm,hfloor⟩ lap =>
    ContinuumTarget.direct_continuum_inverse L hβ r g lap hm hfloor

end ThermalCrystals.PhysicalBoundary
