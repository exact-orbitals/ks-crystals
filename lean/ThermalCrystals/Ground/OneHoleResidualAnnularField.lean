import ThermalCrystals.Ground.OneHoleP4ChartPatch
import ThermalCrystals.Ground.OneHoleIndependentFieldTransfer

/-! # Independent-centre field input for the annular trace

Only the observation patch moves. The cutoff, the chart column and the
reinserted particle all use the original receiver c. The producer fixes
the same smear before the chart radius and the ground ensemble.
-/

namespace ThermalCrystals.Ground

open PhysicalBoundary

theorem oneHole_independent_chart_mass_of_even_patch :
    oneHole_independent_chart_weighted_mass_statement := by
  intro Λ M c _ρ _Z δ _hc hδ A cap hcap
  simpa only [oneHolePatchWeight, OneHoleField.joined, fullSmearChart_eq_smearChart] using
    oneHole_even_independent_chart_smear A M c hδ hcap

/-- The trace transfer uses chart order k + 3 and the same Green function. -/
theorem oneHole_restored_field_of_even_patch (hJet : oneHole_trace_jet_statement) :
    oneHole_restored_field_small_smear_statement :=
  oneHole_restored_field_small_smear_holds hJet oneHole_independent_chart_mass_of_even_patch

end ThermalCrystals.Ground
