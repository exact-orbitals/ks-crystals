module

public import ThermalCrystals.SupercellGeometry

/-! # Balls on the supercell torus -/

@[expose] public noncomputable section
open MeasureTheory Set
namespace ThermalCrystals.Interacting

/-- The projection of a closed ball of `ℝ³` to the torus. It is measurable for every centre and
every size of the supercell, also when the ball crosses the boundary of the fundamental cell. -/
def torusBall (S : Lattice) (z : Phys) (a : ℝ) : Set Cell :=
  (fun v => toCell (toCoord S v)) '' Metric.closedBall z a

theorem measurableSet_radialCoreBall (S : Lattice) (z : Phys) (a : ℝ) : MeasurableSet (torusBall S z a) := by
  let T := (Matrix.toLin' S.A⁻¹).toContinuousLinearMap.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toContinuousLinearMap
  have hc : Continuous fun v : Phys => toCell (toCoord S v) :=
    (continuous_pi fun i => (AddCircle.continuous_mk' (1:ℝ)).comp (continuous_apply i)).comp T.continuous
  exact ((isCompact_closedBall z a).image hc).isClosed.measurableSet

end ThermalCrystals.Interacting
