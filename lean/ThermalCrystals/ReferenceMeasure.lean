module

public import ThermalCrystals.FreeElectrons

/-!
# The reference measure on the cell

It is the volume of the lattice cell times the Haar probability measure. -/

open MeasureTheory Filter Topology
open scoped ENNReal

@[expose] public noncomputable section

namespace ThermalCrystals

lemma ae_cellMeasure_iff (L : Lattice) {p : Cell → Prop} :
    (∀ᵐ θ ∂cellMeasure L, p θ) ↔ ∀ᵐ θ ∂μcell, p θ := by
  have h : ENNReal.ofReal L.vol ≠ 0 := by simpa using vol_pos L
  simp only [ae_iff, cellMeasure_apply, mul_eq_zero, h, false_or]

end ThermalCrystals
