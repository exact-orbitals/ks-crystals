module

public import ThermalCrystals.ForceBalanceInverseDivergence

/-! # The Fejér weights, and the inverse derivative with these weights -/

@[expose] public noncomputable section
namespace ThermalCrystals.ForceBalance
local notation "Mode" => Fin 3 → ℤ

/-- The frequencies with all components of absolute value at most `k`. -/
def fejerBox (k : ℕ) : Finset Mode := Fintype.piFinset fun _ => Finset.Icc (-(k:ℤ)) k

/-- The Fejér weight `∏_i (1 - |n_i| / (k + 1))`. -/
def fejerWeight (k : ℕ) (n : Mode) : ℝ := ∏ i, (1 - ((n i).natAbs:ℝ)/((k:ℝ)+1))

theorem fejerBox_neg (k : ℕ) (n : Mode) : n ∈ fejerBox k ↔ -n ∈ fejerBox k := by
  simp only [fejerBox,Fintype.mem_piFinset,Finset.mem_Icc,Pi.neg_apply]
  constructor <;> intro h i <;> have := h i <;> omega

theorem fejerWeight_neg (k : ℕ) (n : Mode) : fejerWeight k (-n) = fejerWeight k n := by
  simp [fejerWeight]

theorem fejerWeight_mem_unit {k : ℕ} {n : Mode} (hn : n ∈ fejerBox k) :
    0 ≤ fejerWeight k n ∧ fejerWeight k n ≤ 1 := by
  have hb := Fintype.mem_piFinset.mp hn
  have h (i) : 0 ≤ 1-((n i).natAbs:ℝ)/((k:ℝ)+1) ∧ 1-((n i).natAbs:ℝ)/((k:ℝ)+1) ≤ 1 := by
    have hi := Finset.mem_Icc.mp (hb i)
    have hn' : (n i).natAbs ≤ k := by omega
    have hr : ((n i).natAbs:ℝ) ≤ (k:ℝ) := by exact_mod_cast hn'
    constructor
    · apply sub_nonneg.mpr
      apply (div_le_one (by positivity)).mpr
      linarith
    · have z : 0 ≤ ((n i).natAbs:ℝ)/((k:ℝ)+1) := by positivity
      linarith
  exact ⟨Finset.prod_nonneg (fun i _ => (h i).1), Finset.prod_le_one₀
    (fun i _ => (h i).1) (fun i _ => (h i).2)⟩

/-- The Fejér weight times the symbol of the inverse derivative. -/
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

end ThermalCrystals.ForceBalance
