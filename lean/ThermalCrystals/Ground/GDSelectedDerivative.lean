import ThermalCrystals.Ground.GDNuclearOffCentre
import ThermalCrystals.Ground.OneHoleNuclearSelectedSector

namespace ThermalCrystals.Ground

theorem oneHoleNuclear_gd_selected_derivative : CFinalGDSelectedDerivative := by
  intro Λ M l hl E c ρ_c Z δ r₀ _hc hδ hr₀ _hρ _hδr k hn a p S y z T _hne hfit hdom hfin
  exact oneHoleNuclear_selected_derivative E c y Z hδ hr₀ k a hn hfit hdom hfin

end ThermalCrystals.Ground
