module

public import ThermalCrystals.CrystalPotential
public import ThermalCrystals.DensityRegularity
public import ThermalCrystals.ExchangeCorrelation
public import ThermalCrystals.Ground.GroundDensityFloor
public import ThermalCrystals.Ground.GroundState
public import ThermalCrystals.OneBodyInverse
public import ThermalCrystals.PositiveTemperature
public import ThermalCrystals.PotentialClasses
public import ThermalCrystals.SpinDensityRepresentation
public import ThermalCrystals.UniformDensityFloor
public meta import Lean.Elab.Command

/-!
# The proofs of the main theorems

This file imports the modules that prove the theorems of `Challenge.lean`. It fails to compile unless
each main theorem exists and depends only on `propext`, `Classical.choice` and `Quot.sound`.
-/

open Lean Elab Command in
elab "#require_standard_axioms " id:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverload id
  let axioms ← liftCoreM <| collectAxioms name
  for ax in axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "{name} depends on the axiom {ax}"
  logInfo m!"{name} depends on axioms: {axioms}"

#require_standard_axioms ThermalCrystals.Interacting.positive_temperature_representation
#require_standard_axioms ThermalCrystals.Interacting.spin_density_representation
#require_standard_axioms ThermalCrystals.Interacting.IsGibbsLimit.exists_spin_limits
#require_standard_axioms ThermalCrystals.Ground.ground_state_representation
#require_standard_axioms ThermalCrystals.one_body_inverse
#require_standard_axioms ThermalCrystals.one_body_density_regularity
#require_standard_axioms ThermalCrystals.density_limit_regularity
#require_standard_axioms ThermalCrystals.Interacting.uniform_density_floor
#require_standard_axioms ThermalCrystals.Ground.ground_density_floor
#require_standard_axioms ThermalCrystals.crystal_potential
#require_standard_axioms ThermalCrystals.potential_classes
#require_standard_axioms ThermalCrystals.Interacting.hartree_continuous
