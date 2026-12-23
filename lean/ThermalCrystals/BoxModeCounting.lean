module

public import ThermalCrystals.Defs

/-! The number of integer frequencies in a cube, for the plane waves of the electrons that are
spread over a box. -/

open MeasureTheory
@[expose] public noncomputable section
namespace ThermalCrystals

/-- Side of a frequency cube large enough for `n` spatial modes. -/
def boxModeSide (n : ℕ) : ℕ := ⌈(n : ℝ) ^ (1 / 3 : ℝ)⌉₊

/-- The cube contains at least `n` modes, including the empty case. -/
theorem boxModeSide_card (n : ℕ) : n ≤ boxModeSide n ^ 3 := by
  have ht : 0 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (by positivity) _
  have hp : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ n)]
    norm_num
  have hh := pow_le_pow_left₀ ht (Nat.le_ceil ((n : ℝ) ^ (1 / 3 : ℝ))) 3
  rw [hp] at hh
  exact_mod_cast hh

/-- An injective choice of spatial frequencies from the requested cube. -/
theorem exists_box_mode_packing (n : ℕ) :
    Nonempty (Fin n ↪ (Fin 3 → Fin (boxModeSide n))) := by
  apply Function.Embedding.nonempty_of_card_le
  simpa using boxModeSide_card n

/-- Quantitative ceiling control for the mode cube. -/
theorem boxModeSide_sq_le (n : ℕ) :
    (boxModeSide n : ℝ) ^ 2 ≤ 2 * (n : ℝ) ^ (2 / 3 : ℝ) + 2 := by
  let t := (n : ℝ) ^ (1 / 3 : ℝ)
  have ht : 0 ≤ t := Real.rpow_nonneg (by positivity) _
  have hm : (boxModeSide n : ℝ) ≤ t + 1 := (Nat.ceil_lt_add_one ht).le
  have ht2 : t ^ 2 = (n : ℝ) ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ n)]
    congr 1
    norm_num
  have hm0 : (0 : ℝ) ≤ boxModeSide n := by positivity
  nlinarith [sq_nonneg (t - 1)]

end ThermalCrystals
