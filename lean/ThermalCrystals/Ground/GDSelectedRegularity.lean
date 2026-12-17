import ThermalCrystals.Ground.GDSelectedCubic
import ThermalCrystals.Ground.GDSelectedDerivative

/-! Final readout on the integrated GD replay path. The only inputs
are the slim jet and the named masked residual. -/

namespace ThermalCrystals.Ground

theorem oneHoleNuclear_gd_regularity
    (hJet : oneHole_trace_jet_statement) (hRes : oneHole_uniform_trace_residual_statement) :
    oneHole_nuclear_chart_regularity_statement :=
  cfinalGD_nuclear_of_selected hJet hRes oneHoleNuclear_gd_selected_derivative
    (oneHoleNuclear_gd_selected_fourier hJet hRes)

end ThermalCrystals.Ground
