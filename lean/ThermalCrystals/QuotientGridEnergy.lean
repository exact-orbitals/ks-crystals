import ThermalCrystals.QuotientThermal
import ThermalCrystals.ResidualSummation

/-! Signed energy density and the energy term in the hydrodynamic potential
formula on the original grid. The occupation sum is per cell; division by L.vol
converts it to the physical density normalization before division by ρ. -/
open MeasureTheory Filter Set Topology
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.QuotientThermal
variable {L : Lattice} {β μ : ℝ} {v ρ : Cell → ℝ} {G : ℕ}
local notation "J" => Fin 3 → Fin G

def energyDensity (R : GridFDRep L β μ v ρ G) (x : Cell) : ℝ :=
  ((G:ℝ)^3)⁻¹ * ∑ j : J, ∑' i, fd β μ (energy R j i) * energy R j i *
    ‖(R.E (gridPoint G j)).φ i x‖^2

end ThermalCrystals.QuotientThermal
