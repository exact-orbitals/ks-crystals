import ThermalCrystals.Ground.OneHoleResidualAnnularBudget
import ThermalCrystals.Ground.OneHoleResidualAnnularField

/-! # Applying the arbitrary-centre field bound to the fixed kinetic window -/

namespace ThermalCrystals.Ground

/-- At d = δ/4 the outer mask recovers the trace from width e.
The frozen observation window still uses s3aBoxConst Λ * (2*δ). -/
theorem oneHole_uniform_residual_local_kinetic_of_jet_increment
    (hJet : oneHole_trace_jet_statement)
    (hIncrement : oneHole_uniform_residual_increment_statement) :
    oneHole_uniform_residual_local_kinetic_statement :=
  oneHole_uniform_residual_local_kinetic_of_restored_field hJet hIncrement
    (oneHole_restored_field_of_even_patch hJet)

theorem oneHole_uniform_trace_residual_of_jet_increment
    (hJet : oneHole_trace_jet_statement)
    (hIncrement : oneHole_uniform_residual_increment_statement) :
    oneHole_uniform_trace_residual_statement :=
  oneHole_uniform_trace_residual_of_local_kinetic hJet hIncrement
    (oneHole_uniform_residual_local_kinetic_of_jet_increment hJet hIncrement)

end ThermalCrystals.Ground
