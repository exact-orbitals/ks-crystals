module

public import ThermalCrystals.Ground.OneHoleHeldForm
public import ThermalCrystals.Ground.NormingExteriorFormHilbert
public import ThermalCrystals.Ground.MixedSobolevPointValue

/-! # The Hilbert space of the shifted one-hole form -/

@[expose] public noncomputable section

open MeasureTheory Metric Set

namespace ThermalCrystals.Ground

/-- Hilbert realization of the held form on the exterior with a diagonal shift including the regular
nuclear constant. -/
abbrev GroundCell.OneHoleShiftedExteriorForm {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
    (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
    (receiver : Cell) (width shift : ℝ) :=
  NormingFormRealization.{0, 0} (ColumnSpace (Λ.supercell l hl) (spectators M l))
    {v | OneHoleFormDomain receiver width v}
    (E.oneHoleShiftedFormPair g receiver
      (shift + oneHoleNuclearPart M l hl g receiver 0) 0)

end ThermalCrystals.Ground
