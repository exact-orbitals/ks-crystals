module

public import ThermalCrystals.DensityMatrix

/-! The density matrix of one electron in a plane wave. -/

open MeasureTheory Filter Set Topology Complex InnerProductSpace
open scoped ENNReal InnerProductSpace
@[expose] public noncomputable section
namespace ThermalCrystals.OneModeDensityMatrix
open DensityMatrix

/-- The density matrix with occupation one in the plane wave `j` and zero in all others. -/
def oneMode (L : Lattice) (κ : Fin 3 → ℝ) (j : ℕ) : DensityMatrix where
  φ := (freeEigenbasis L κ).φ
  n i := if i = j then 1 else 0
  memL2 := (freeEigenbasis L κ).memL2
  orthonormal := (freeEigenbasis L κ).orthonormal
  occ_nonneg i := by split_ifs <;> norm_num
  occ_le_two i := by split_ifs <;> norm_num
  trace_summable := (hasSum_ite_eq j (1 : ℝ)).summable

end ThermalCrystals.OneModeDensityMatrix
