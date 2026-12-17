import Mathlib

/-! Finite rectangular Fourier weights used on the signed folded distribution. -/
noncomputable section
namespace ThermalCrystals.SharedWard
local notation "Mode" => Fin 3 → ℤ

def fejerBox (k : ℕ) : Finset Mode := Fintype.piFinset fun _ => Finset.Icc (-(k:ℤ)) k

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

end ThermalCrystals.SharedWard
