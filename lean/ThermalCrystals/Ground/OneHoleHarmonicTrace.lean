import ThermalCrystals.Ground.OneHoleExteriorForm
import ThermalCrystals.Ground.OneHoleAmbientJetLift

/-! # The harmonic trace reduction with the form inputs discharged -/

namespace ThermalCrystals.Ground

/-- The one-hole chart jet implies the exact frozen harmonic trace asymptotics statement. -/
theorem oneHole_harmonic_trace_asymptotics_of_slim_jet
    (hJet : oneHole_trace_jet_statement) :
    oneHole_harmonic_trace_asymptotics_statement :=
  oneHole_harmonic_trace_asymptotics_of_trace_jet_and_lift oneHole_ambient_jet_lift_holds hJet

end ThermalCrystals.Ground
