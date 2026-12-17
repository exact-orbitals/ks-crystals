import ThermalCrystals.Ground.OneHoleJetTop
import ThermalCrystals.Ground.OneHoleHarmonicTrace

/-! # The one-hole trace jet and the harmonic trace asymptotics from lifted regularity alone

The form realization (`oneHole_shifted_form_realization_holds`) and the jet lift
(`oneHole_ambient_jet_lift_holds`) are proved, so the trace jet and the frozen harmonic trace asymptotics statement
follow from `oneHole_lifted_regularity_statement` alone.
-/

namespace ThermalCrystals.Ground

/-- The one-hole trace jet from the lifted regularity alone. -/
theorem oneHole_trace_jet_of_lifted_regularity_alone
    (hLR : oneHole_lifted_regularity_statement) : oneHole_trace_jet_statement :=
  oneHole_trace_jet_of_lifted_regularity oneHole_shifted_form_realization_holds
    oneHole_ambient_jet_lift_holds hLR

end ThermalCrystals.Ground
