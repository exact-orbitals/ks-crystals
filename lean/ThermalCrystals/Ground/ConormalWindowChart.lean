module

public import ThermalCrystals.Ground.TwoTagCount
public import ThermalCrystals.Ground.CountMoment
public import ThermalCrystals.Ground.GroundEstimates
public import ThermalCrystals.Ground.TwoColumnChartGradient
public import ThermalCrystals.Ground.TwoHoleMultiplierIMS
public import ThermalCrystals.Ground.TransportChart

/-! # Exact physical displacement-chart measure for both tagged windows -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal
namespace ThermalCrystals.Ground
open Interacting RadialCountCutoff ForceBalance Transport
local notation "μ" => (volume : Measure Phys)

/-- Translation and projection preserve physical volume from the displacement ball to its embedded
cell window. -/
theorem measurePreserving_displacement_window {S : Lattice} {a : ℝ} (ha : 0≤a) (fit : ChartFits S a) (X : Phys) :
    MeasurePreserving (fun x => greenProjection S (x+X)) ((μ).restrict (closedBall 0 a))
      ((cellMeasure S).restrict (torusBall S X a)) := by
  let D := hardyChartRegion S (Transport.centredChart S X)
  let U := torusBall S X a
  have eq : reducePosition S ⁻¹' U ∩ D=closedBall X a := by
    ext x
    constructor
    · rintro ⟨h,hx⟩
      have := (mem_radialCoreBall_iff_chartPoint fit le_rfl X (reducePosition S x)).mp h
      rw [chartPoint_reducePosition_of_mem S X hx] at this
      exact mem_closedBall_iff_norm.mpr this
    · intro hx
      exact ⟨⟨x,hx,rfl⟩,closedBall_subset_chartRegion fit X ((closedBall_subset_closedBall (by linarith : a≤2*a)) hx)⟩
  have mU : MeasurableSet U := measurableSet_radialCoreBall ..
  have proj : MeasurePreserving (reducePosition S) ((μ).restrict D) (cellMeasure S) := project_chart_preserving S _
  have p := proj.restrict_preimage mU
  rw [Measure.restrict_restrict (mU.preimage proj.measurable),eq] at p
  have shift := (measurePreserving_add_right μ X).restrict_preimage (measurableSet_closedBall (x:=X) (ε:=a))
  have pre : (fun x : Phys => x+X) ⁻¹' closedBall X a=closedBall 0 a := by
    ext x
    simp [mem_closedBall,dist_eq_norm]
  rw [pre] at shift
  exact p.comp shift

end ThermalCrystals.Ground
