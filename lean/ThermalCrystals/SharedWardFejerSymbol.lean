import ThermalCrystals.SharedWardInverseDivergence
import ThermalCrystals.SharedWardFejerMask

/-! The regularized inverse derivative uses the same signed-density Fejér
mask at every supercell size. -/
noncomputable section
namespace ThermalCrystals.SharedWard
local notation "Mode" => Fin 3 → ℤ

def fejerInverseSymbol (L : Lattice) (i : Fin 3) (k : ℕ) (n : Mode) : ℂ :=
  (fejerWeight k n : ℂ) * inverseDerivativeSymbol L i n

theorem fejerInverseSymbol_bound (L : Lattice) (i : Fin 3) {k : ℕ} {n : Mode} (hn : n ∈ fejerBox k) :
    ‖fejerInverseSymbol L i k n‖ ≤ ‖inverseDerivativeSymbol L i n‖ := by
  rw [fejerInverseSymbol,norm_mul,Complex.norm_real,Real.norm_of_nonneg (fejerWeight_mem_unit hn).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (fejerWeight_mem_unit hn).2

theorem fejerInverseSymbol_neg (L : Lattice) (i : Fin 3) (k : ℕ) (n : Mode) :
    fejerInverseSymbol L i k (-n) = -fejerInverseSymbol L i k n := by
  have hm : L.momentum 0 (-n) = -L.momentum 0 n := by
    funext j
    simp [Lattice.momentum,Matrix.mulVec,dotProduct,Finset.sum_neg_distrib]
  have hs : L.lapSymbol (-n) = L.lapSymbol n := by simp [Lattice.lapSymbol,Lattice.kin,hm]
  simp [fejerInverseSymbol,fejerWeight_neg,inverseDerivativeSymbol,hm,hs,neg_div]

end ThermalCrystals.SharedWard
