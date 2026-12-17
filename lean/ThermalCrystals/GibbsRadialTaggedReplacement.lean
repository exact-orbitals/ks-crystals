import ThermalCrystals.SharedWardDoubleSmear
import ThermalCrystals.GibbsShortRangeGreenTransfer
import ThermalCrystals.GibbsCellMass

/-! # Physical radial replacement of one tagged electron in a gated Gibbs configuration -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Convolution
namespace ThermalCrystals.PhysicalBoundary
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

private instance : μcell.IsAddHaarMeasure := by unfold μcell; infer_instance
private instance : μcell.IsNegInvariant := ⟨(measurePreserving_pi (fun _ : Fin 3 => AddCircle.haarAddCircle)
  (fun _ => AddCircle.haarAddCircle) (fun _ => Measure.measurePreserving_neg (AddCircle.haarAddCircle : Measure UnitAddCircle))).map_eq⟩

end ThermalCrystals.PhysicalBoundary
