import ThermalCrystals.Ground.TheoremJBSourcePhysSymbol
import ThermalCrystals.Ground.TheoremJBSourceFieldSphere
import ThermalCrystals.Ground.TheoremJBSourceLiftAE

/-!
# Theorem J (R-inst-B): a square-root bound

`sqrt_le_of_le_sq`: `√x ≤ C` from `x ≤ C²` and `0 ≤ C`.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace Nat
namespace ThermalCrystals.Ground
open AxisBootstrap PhysicalBoundary Transport

theorem sqrt_le_of_le_sq {x C : ℝ} (hC : 0 ≤ C) (hx : x ≤ C ^ 2) : Real.sqrt x ≤ C :=
  (Real.sqrt_le_sqrt hx).trans (Real.sqrt_sq hC).le

namespace GroundCell

end GroundCell

end ThermalCrystals.Ground
