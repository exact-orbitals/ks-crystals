module

public import ThermalCrystals.Ground.CornerDipole
public import ThermalCrystals.Ground.AngularProjection

/-! # The dipole vector of the leading trace -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology Asymptotics
namespace ThermalCrystals.Ground
open AxisBootstrap

/-- The vector `u = H ψ(0)`, with components `∑_j H_{ij} ψ_j(0)`. -/
def leadingTraceDipole (H : Fin 3 → Fin 3 → ℝ) (ψ : Fin 3 → Phys → ℂ) : Fin 3 → ℂ :=
  fun i => ∑ j : Fin 3, (H i j : ℂ) * ψ j 0

end ThermalCrystals.Ground
