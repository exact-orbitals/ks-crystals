import ThermalCrystals.Ground.OneHoleJetTopHolds
import ThermalCrystals.Ground.OneHoleJetLiftLocalCarrierInner
import ThermalCrystals.Ground.OneHoleResidualAnnularFinal
import ThermalCrystals.Ground.OneHoleJetIncrementAssembly
import ThermalCrystals.Ground.OneHoleChartWeightedMass
import ThermalCrystals.Ground.OneHoleJetLiftLocalCarrierWeighted

/-! # The one-hole trace jet and residual

One all-orders witness gives the trace jet, and a direct weighted increment gives the
uniform trace residual. -/

set_option autoImplicit false
open MeasureTheory
namespace ThermalCrystals.Ground

theorem cold_trace_jet : oneHole_trace_jet_statement :=
  oneHole_trace_jet_of_lifted_regularity_alone oneHole_lifted_regularity_holds

theorem cold_trace_residual : oneHole_uniform_trace_residual_statement :=
  oneHole_uniform_trace_residual_of_jet_increment cold_trace_jet
    (oneHole_uniform_residual_increment_of_chart_moments_and_first_lift
      oneHole_chart_weighted_mass oneHole_weighted_first_lift_holds)

end ThermalCrystals.Ground
