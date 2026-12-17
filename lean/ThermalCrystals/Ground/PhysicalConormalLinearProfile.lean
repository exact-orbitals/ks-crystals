import ThermalCrystals.Ground.PhysicalConormalLinearCoefficients
import ThermalCrystals.Ground.PhysicalModeRadialMultiplier

/-! # The raised-dimensional radial profile of a Cartesian linear interaction -/

noncomputable section
open MeasureTheory Set Metric
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnEngine
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
local notation "Sphere" => sphere (0:Phys) 1

/-- The radial coefficient with exactly the normalization of the physical
lift. A profile may be evaluated before assigning it a Euclidean dimension. -/
def normalizedModeAtRadius (k : SphIdx) (u : Phys → H) (r : ℝ) : H :=
  r⁻¹^k.1 • realModeCoefficient k u r

end ThermalCrystals.Ground.LiftRegularity
