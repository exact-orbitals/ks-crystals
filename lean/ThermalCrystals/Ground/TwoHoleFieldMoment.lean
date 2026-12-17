import ThermalCrystals.Ground.TwoHoleFieldMark
import ThermalCrystals.Ground.TwoHolePacketGeometry
import ThermalCrystals.GibbsFarFieldWeightedMoment

/-! # The unconditioned field moment on a masked physical two-tag chart -/

noncomputable section
open Set MeasureTheory Metric Filter
open scoped ENNReal NNReal Topology Convolution
namespace ThermalCrystals.Ground
open PhysicalBoundary

private theorem fieldEnergy_measurable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (η : NeutralSmear) {O : Set Phys} (hO : IsCompact O) (p : Fin 3 → ℝ) :
    Measurable (fun q => WardShell.fieldEnergy O (fullSmearChart E.cell η q p)) := by
  let S := Λ.supercell l hl
  have red : Continuous (toCoord S) := (toCoordCLM S).continuous
  have cc : Continuous (fun y => toCell (p+toCoord S y)) :=
    (continuous_pi fun i => (AddCircle.continuous_mk' (1:ℝ)).comp (continuous_apply i)).comp
      (continuous_const.add red)
  let t (q : SectorConfig (M.q*l^3)) (v : Phys) :=
    ‖neutralField S E.cell.green η (chargeList M hl q) (toCell (p+toCoord S v))‖^2
  have f : Continuous t.uncurry := ((E.cell.continuous_configurationField η).comp
    ((cc.comp continuous_snd).prodMk continuous_fst)).norm.pow 2
  exact ((continuous_parametric_integral_of_continuous (f:=t) f hO).congr fun q =>
    (fullSmearChart_energy E.cell η q p O).symm).measurable

end ThermalCrystals.Ground
