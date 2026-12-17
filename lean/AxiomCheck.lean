import ThermalCrystals.Ground.GroundState
import ThermalCrystals.PositiveTemperature

/-! The build fails unless each main theorem exists and depends only on propext, Classical.choice, Quot.sound. -/

open Lean Elab Command in
elab "#require_standard_axioms " id:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverload id
  let axioms ← liftCoreM <| collectAxioms name
  for ax in axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "{name} depends on the axiom {ax}"
  logInfo m!"{name} depends on axioms: {axioms}"

#require_standard_axioms ThermalCrystals.PhysicalBoundary.positive_temperature_representation
#require_standard_axioms ThermalCrystals.PhysicalBoundary.positive_temperature_weakL3_boundary_with_residual
#require_standard_axioms ThermalCrystals.PhysicalBoundary.positive_temperature_weakL3_boundary
#require_standard_axioms ThermalCrystals.Ground.ground_contact
#require_standard_axioms ThermalCrystals.Ground.ground_state_representation
