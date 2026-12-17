import ThermalCrystals.Defs

/-! Explicit cube counting and sine-mode pointwise bounds for the fixed-box Slater construction. -/
open MeasureTheory
noncomputable section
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

/-- A zero-extended normalized tensor sine formula on an open rectangular box.
The normalization and Sobolev realization are separate analytic obligations. -/
def boxTensorSine (a L : Fin 3 → ℝ) (k : Fin 3 → ℕ) (x : Fin 3 → ℝ) : ℝ :=
  if ∀ j, a j < x j ∧ x j < a j + L j then
    Real.sqrt (8 / (∏ j, L j)) *
      ∏ j, Real.sin (((k j + 1 : ℕ) : ℝ) * Real.pi * (x j - a j) / L j)
  else 0

/-- The sine formula vanishes off the closed box. -/
theorem boxTensorSine_outside (a L : Fin 3 → ℝ) (k : Fin 3 → ℕ)
    (x : Fin 3 → ℝ) (hx : ¬ ∀ j, a j ≤ x j ∧ x j ≤ a j + L j) :
    boxTensorSine a L k x = 0 := by
  apply if_neg
  intro h
  exact hx (fun j => ⟨(h j).1.le, (h j).2.le⟩)

/-- Uniform one-mode square bound independent of frequency. -/
theorem boxTensorSine_sq_le (a L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j)
    (k : Fin 3 → ℕ) (x : Fin 3 → ℝ) :
    boxTensorSine a L k x ^ 2 ≤ 8 / (∏ j, L j) := by
  have hp : 0 < ∏ j, L j := Finset.prod_pos (fun j _ => hL j)
  unfold boxTensorSine
  split_ifs
  · rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hs : (∏ j, Real.sin (((k j + 1 : ℕ) : ℝ) * Real.pi * (x j - a j) / L j)) ^ 2 ≤ 1 := by
      rw [← Finset.prod_pow]
      exact Finset.prod_le_one₀ (fun j _ => sq_nonneg _) (fun j _ => Real.sin_sq_le_one _)
    nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 8) hp.le]
  · simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (div_nonneg (by norm_num : (0 : ℝ) ≤ 8) hp.le)

/-- The free Dirichlet kinetic eigenvalue expression for a tensor sine mode.
The factor `1/2` is the physical kinetic convention. -/
def boxSineEnergy (L : Fin 3 → ℝ) (k : Fin 3 → ℕ) : ℝ :=
  (Real.pi ^ 2 / 2) * ∑ j, (((k j + 1 : ℕ) : ℝ) / L j) ^ 2

/-- Each frequency in the cube costs at most a box-dependent constant times
its squared side. This is a bound on the explicit eigenvalue expression. -/
theorem boxSineEnergy_le (L : Fin 3 → ℝ) (k : Fin 3 → ℕ) (m : ℕ)
    (hk : ∀ j, k j < m) :
    boxSineEnergy L k ≤ ((Real.pi ^ 2 / 2) * ∑ j, (L j)⁻¹ ^ 2) * (m : ℝ) ^ 2 := by
  unfold boxSineEnergy
  calc
    _ ≤ (Real.pi ^ 2 / 2) * ∑ j, (m : ℝ) ^ 2 * (L j)⁻¹ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro j _
      have hkj : ((k j + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hk j
      have hkj0 : (0 : ℝ) ≤ ((k j + 1 : ℕ) : ℝ) := by positivity
      rw [div_eq_mul_inv, mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- The requested `n^(5/3)+n` growth for a cube-packed list of eigenvalues.
This does not assert the still-separate Slater kinetic identity. -/
theorem boxSineEnergy_sum_le (L : Fin 3 → ℝ) {n : ℕ} (k : Fin n → Fin 3 → ℕ)
    (hk : ∀ i j, k i j < boxModeSide n) :
    (∑ i, boxSineEnergy L (k i)) ≤
      (2 * ((Real.pi ^ 2 / 2) * ∑ j, (L j)⁻¹ ^ 2)) *
        ((n : ℝ) ^ (5 / 3 : ℝ) + n) := by
  let c : ℝ := (Real.pi ^ 2 / 2) * ∑ j, (L j)⁻¹ ^ 2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hsum : (∑ i, boxSineEnergy L (k i)) ≤ (n : ℝ) * (c * (boxModeSide n : ℝ) ^ 2) := by
    calc
      _ ≤ ∑ _i : Fin n, c * (boxModeSide n : ℝ) ^ 2 :=
        Finset.sum_le_sum (fun i _ => boxSineEnergy_le L (k i) _ (hk i))
      _ = _ := by simp
  have he : (n : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) = (n : ℝ) ^ (5 / 3 : ℝ) := by
    by_cases hn : n = 0
    · subst n
      norm_num
    · have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      calc
        _ = (n : ℝ) ^ ((1 : ℝ) + 2 / 3) := by rw [Real.rpow_add hnpos, Real.rpow_one]
        _ = _ := by norm_num
  calc
    _ ≤ (n : ℝ) * (c * (boxModeSide n : ℝ) ^ 2) := hsum
    _ ≤ (n : ℝ) * (c * (2 * (n : ℝ) ^ (2 / 3 : ℝ) + 2)) := by
      gcongr
      exact boxModeSide_sq_le n
    _ = (2 * c) * ((n : ℝ) ^ (5 / 3 : ℝ) + n) := by rw [← he]; ring

/-- The unit-box lowest sine mode at its center has square eight. -/
theorem boxTensorSine_probe :
    boxTensorSine (fun _ => 0) (fun _ => 1) (fun _ => 0) (fun _ => 1 / 2) ^ 2 = 8 := by
  have hs : Real.sin (Real.pi * (1 / 2)) = 1 := by
    convert Real.sin_pi_div_two using 1 <;> ring
  norm_num [boxTensorSine, hs, Real.sq_sqrt]

end ThermalCrystals
