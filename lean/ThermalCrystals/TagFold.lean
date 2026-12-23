module

public import ThermalCrystals.GibbsPrimitiveDensity
public import ThermalCrystals.ElectronicKernelSampling

/-! # The folded position of one electron -/

@[expose] public noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace ThermalCrystals.Interacting
variable {L : Lattice} {M : NeutralMotif L} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "N" => M.q*l^3

/-- The position of one electron, folded to the unit cell, is a quasi measure preserving map. -/
theorem tag_fold_qmp (i : Fin N) :
    QuasiMeasurePreserving (fun x : SectorConfig N => l • (x i).1)
      (fermionConfigMeasure (L.supercell l hl) N) μcell := by
  let S := L.supercell l hl
  have one : QuasiMeasurePreserving Prod.fst (spaceSpinMeasure S) (cellMeasure S) :=
    Measure.quasiMeasurePreserving_fst
  exact (cellFold_preserving l hl).quasiMeasurePreserving.comp
    ((one.mono_right Measure.smul_absolutelyContinuous).comp
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin N => spaceSpinMeasure S) i))

end ThermalCrystals.Interacting
