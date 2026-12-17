import ThermalCrystals.SupercellGeometry

/-! # Physical count patches on the supertorus -/
noncomputable section
open MeasureTheory Set
namespace ThermalCrystals.PhysicalBoundary

/-- Projection of a physical closed ball. It is measurable for all centers and
supercell sizes, including when the ball crosses a seam. -/
def radialCoreBall (S : Lattice) (z : Phys) (a : ℝ) : Set Cell :=
  (fun v => toCell (toCoord S v)) '' Metric.closedBall z a

theorem measurableSet_radialCoreBall (S : Lattice) (z : Phys) (a : ℝ) : MeasurableSet (radialCoreBall S z a) := by
  let T := (Matrix.toLin' S.A⁻¹).toContinuousLinearMap.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toContinuousLinearMap
  have hc : Continuous fun v : Phys => toCell (toCoord S v) :=
    (continuous_pi fun i => (AddCircle.continuous_mk' (1:ℝ)).comp (continuous_apply i)).comp T.continuous
  exact ((isCompact_closedBall z a).image hc).isClosed.measurableSet

end ThermalCrystals.PhysicalBoundary
