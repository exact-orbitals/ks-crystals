import ThermalCrystals.Ground.ColdWeightedShortForce
import ThermalCrystals.Ground.ColdWeightedHessianAbsorption
import ThermalCrystals.Ground.ColdWeightedShellPhysical

/-! # Ground estimates for the signed Ward and zero-temperature boundary theorems -/

noncomputable section
namespace ThermalCrystals.Ground
open PhysicalBoundary

/-- A local count moment and the weighted Hessian bound of degree at least one supply
the shell-transfer inputs for the cold boundary and the tagged Hessian and short-force
inputs for the signed Ward theorem. The short-force majorant holds for every Green smear. -/
theorem groundRowInputs_of_count_and_weightedHessian {Λ : Lattice} {M : NeutralMotif Λ}
    {m : ℕ} (hm : 1 ≤ m) (moment : GroundCountExpMoment M) (hess : GroundWeightedTaggedHessian M m) :
    GroundCountExpMoment M ∧ GroundTaggedShellTransfer M ∧ GroundUniformTaggedHessian M ∧
      ∀ (η : NeutralSmear) (a : ℝ), GreenSmear a η.profile → GroundUniformShortForceMajorant M η :=
  ⟨moment, groundTaggedShellTransfer_of_weightedHessian hess,
    groundUniformTaggedHessian_of_weightedHessian hess,
    fun _ _ hη => groundUniformShortForceMajorant_of_weightedHessian hm hess hη⟩

/-- The physical transfer at count degree one gives uniform regularity of the folded
density, the narrow shell transfer, the intensive tagged Hessian, and the short-force
majorant for every admissible smear, all from the original ground count moment. -/
theorem groundRowInputs_of_physical_count {Λ : Lattice} {M : NeutralMotif Λ}
    (moment : GroundCountExpMoment M) :
    GroundUniformH2 M ∧ GroundTaggedShellTransfer M ∧ GroundUniformTaggedHessian M ∧
      ∀ (η : NeutralSmear) (a : ℝ), GreenSmear a η.profile → GroundUniformShortForceMajorant M η := by
  have hess : GroundWeightedTaggedHessian M 1 :=
    groundWeightedTaggedHessian_of_moment_transfer moment
      (fun η _ hη => groundWeightedShellTransfer_physical Λ M 1 η hη)
  obtain ⟨_, transfer, htag, major⟩ := groundRowInputs_of_count_and_weightedHessian le_rfl moment hess
  exact ⟨groundUniformH2_of_weightedHessian hess, transfer, htag, major⟩

end ThermalCrystals.Ground
