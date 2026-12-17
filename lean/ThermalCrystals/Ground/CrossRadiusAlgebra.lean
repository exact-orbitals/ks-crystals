import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Real algebra for the cross-radius derivative bound
-/

noncomputable section

namespace ThermalCrystals.Ground

/-- The prefactor of the change of variables. -/
def crossRadiusPref (m : ℕ) (r s : ℝ) : ℝ :=
  2 * (((s ^ m)⁻¹ * (r * r ^ (1 - (m : ℤ)))) * ((s ^ 3)⁻¹ * (r ^ 3)⁻¹))

theorem crossRadiusPref_eq (m : ℕ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    crossRadiusPref m r s = 2 * ((s ^ m)⁻¹ * (r ^ m)⁻¹ * (s ^ 3)⁻¹ * r⁻¹) := by
  unfold crossRadiusPref
  rw [zpow_sub₀ hr.ne', zpow_one, zpow_natCast]
  field_simp

theorem crossRadiusPref_pos (m : ℕ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    0 < crossRadiusPref m r s := by
  rw [crossRadiusPref_eq m hr hs]
  positivity

/-- First term: the geometric mean of the two energies. -/
theorem crossRadius_term_energy (m : ℕ) {r s mr ms Ir Is : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hmr : 0 < mr) (hms : 0 < ms) (hIr : 0 ≤ Ir) (hIs : 0 ≤ Is) :
    crossRadiusPref m r s * (r * s ^ 2 * Real.sqrt (Is * Ir)) =
      2 * (Real.sqrt (mr / r ^ (3 + 2 * m) * (ms / s ^ (3 + 2 * m))) *
        (Real.sqrt (r / s) * Real.sqrt (r ^ 2 / mr * Ir * (s ^ 2 / ms * Is)))) := by
  rw [crossRadiusPref_eq m hr hs, ← Real.sqrt_mul (by positivity),
    ← Real.sqrt_mul (by positivity)]
  have e : mr / r ^ (3 + 2 * m) * (ms / s ^ (3 + 2 * m)) * (r / s * (r ^ 2 / mr * Ir * (s ^ 2 / ms * Is))) =
      ((r ^ m)⁻¹ * (s ^ (m + 1))⁻¹) ^ 2 * (Is * Ir) := by
    field_simp
    ring
  rw [e, Real.sqrt_mul (sq_nonneg ((r ^ m)⁻¹ * (s ^ (m + 1))⁻¹)) (Is * Ir),
    Real.sqrt_sq (by positivity)]
  field_simp
  ring

theorem crossRadius_pref_sqrt_count (m : ℕ) {r s mr ms : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hmr : 0 < mr) (hms : 0 < ms) :
    crossRadiusPref m r s * Real.sqrt (s ^ 3 * ms * (r ^ 3 * mr)) =
      2 * r ^ 2 * Real.sqrt (mr / r ^ (3 + 2 * m) * (ms / s ^ (3 + 2 * m))) := by
  have eY : mr / r ^ (3 + 2 * m) * (ms / s ^ (3 + 2 * m)) =
      ((r ^ (m + 3) * s ^ (m + 3))⁻¹) ^ 2 * (s ^ 3 * ms * (r ^ 3 * mr)) := by
    field_simp
    ring
  rw [eY, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), crossRadiusPref_eq m hr hs]
  field_simp
  ring

theorem crossRadius_pref_sqrt_pole (m : ℕ) {r s mr ms : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hmr : 0 < mr) (hms : 0 < ms) :
    crossRadiusPref m r s * Real.sqrt (s ^ 3 * ms * (r * mr)) =
      2 * r * Real.sqrt (mr / r ^ (3 + 2 * m) * (ms / s ^ (3 + 2 * m))) := by
  have eY : mr / r ^ (3 + 2 * m) * (ms / s ^ (3 + 2 * m)) =
      ((r ^ (m + 2) * s ^ (m + 3))⁻¹) ^ 2 * (s ^ 3 * ms * (r * mr)) := by
    field_simp
    ring
  rw [eY, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), crossRadiusPref_eq m hr hs]
  field_simp
  ring

/-- The final combination of the three terms. -/
theorem crossRadius_combine (m : ℕ) {r s mr ms Ir Is ICr ICs Ins In2 K Z Cc Ce Cp Bl Lr Ls Cpair : ℝ}
    (hr : 0 < r) (hrs : r ≤ s) (hmr : 0 < mr) (hms : 0 < ms) (hIr : 0 ≤ Ir) (hIs : 0 ≤ Is)
    (hICr : 0 ≤ ICr) (hICs : 0 ≤ ICs) (hIns : 0 ≤ Ins) (hIn2 : 0 ≤ In2) (hK : 0 ≤ K) (hZ : 0 ≤ Z)
    (hCc : 0 ≤ Cc) (hCe : 0 ≤ Ce) (hCp : 0 ≤ Cp) (hBl : 0 ≤ Bl) (hLr : 0 ≤ Lr) (hLs : 0 ≤ Ls)
    (hCpair : 0 ≤ Cpair) (hLrs : Ls ≤ Lr) (hrL : r * Lr ≤ Bl)
    (hcs : ICs ≤ Cc * Ls * ms) (hcr : ICr ≤ Cc * Lr * mr) (hns : Ins ≤ Ce * ms)
    (hn2 : r ^ 2 * In2 ≤ Cp * mr) :
    crossRadiusPref m r s * (Cpair * (r * s ^ 2 * Real.sqrt (Is * Ir) +
        K * (Real.sqrt (s ^ 3 * ICs) * Real.sqrt (r ^ 3 * ICr)) +
        Z * (Real.sqrt (s ^ 3 * Ins) * Real.sqrt (r ^ 3 * In2)))) ≤
      2 * Cpair * (1 + K * Cc * Bl + Z * Real.sqrt (Ce * Cp)) *
        (Real.sqrt (mr / r ^ (3 + 2 * m) * (ms / s ^ (3 + 2 * m))) *
          (Real.sqrt (r / s) * Real.sqrt (r ^ 2 / mr * Ir * (s ^ 2 / ms * Is)) + r)) := by
  have hs : 0 < s := hr.trans_le hrs
  have hpref := crossRadiusPref_pos m hr hs
  set Y := Real.sqrt (mr / r ^ (3 + 2 * m) * (ms / s ^ (3 + 2 * m))) with hY
  have hY0 : 0 ≤ Y := Real.sqrt_nonneg _
  set E := Real.sqrt (r / s) * Real.sqrt (r ^ 2 / mr * Ir * (s ^ 2 / ms * Is)) with hE
  have hE0 : 0 ≤ E := by positivity
  have t1 := crossRadius_term_energy m hr hs hmr hms hIr hIs
  have t2 := crossRadius_pref_sqrt_count m hr hs hmr hms
  have t3 := crossRadius_pref_sqrt_pole m hr hs hmr hms
  -- the count term
  have h2 : Real.sqrt (s ^ 3 * ICs) * Real.sqrt (r ^ 3 * ICr) ≤
      Cc * Lr * Real.sqrt (s ^ 3 * ms * (r ^ 3 * mr)) := by
    rw [← Real.sqrt_mul (by positivity)]
    have hl : s ^ 3 * ICs * (r ^ 3 * ICr) ≤ (Cc * Lr) ^ 2 * (s ^ 3 * ms * (r ^ 3 * mr)) := by
      have a1 : ICs ≤ Cc * Lr * ms := hcs.trans (by nlinarith [mul_nonneg hCc (sub_nonneg.2 hLrs)])
      have a2 : s ^ 3 * ICs ≤ s ^ 3 * (Cc * Lr * ms) :=
        mul_le_mul_of_nonneg_left a1 (by positivity)
      have a3 : r ^ 3 * ICr ≤ r ^ 3 * (Cc * Lr * mr) :=
        mul_le_mul_of_nonneg_left hcr (by positivity)
      calc s ^ 3 * ICs * (r ^ 3 * ICr) ≤ s ^ 3 * (Cc * Lr * ms) * (r ^ 3 * (Cc * Lr * mr)) :=
            mul_le_mul a2 a3 (by positivity) (by positivity)
        _ = (Cc * Lr) ^ 2 * (s ^ 3 * ms * (r ^ 3 * mr)) := by ring
    calc Real.sqrt (s ^ 3 * ICs * (r ^ 3 * ICr))
        ≤ Real.sqrt ((Cc * Lr) ^ 2 * (s ^ 3 * ms * (r ^ 3 * mr))) := Real.sqrt_le_sqrt hl
      _ = Cc * Lr * Real.sqrt (s ^ 3 * ms * (r ^ 3 * mr)) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  -- the pole term
  have h3 : Real.sqrt (s ^ 3 * Ins) * Real.sqrt (r ^ 3 * In2) ≤
      Real.sqrt (Ce * Cp) * Real.sqrt (s ^ 3 * ms * (r * mr)) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    have a2 : s ^ 3 * Ins ≤ s ^ 3 * (Ce * ms) := mul_le_mul_of_nonneg_left hns (by positivity)
    have a3 : r ^ 3 * In2 ≤ r * (Cp * mr) := by
      have : r ^ 3 * In2 = r * (r ^ 2 * In2) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hn2 hr.le
    calc s ^ 3 * Ins * (r ^ 3 * In2) ≤ s ^ 3 * (Ce * ms) * (r * (Cp * mr)) :=
          mul_le_mul a2 a3 (by positivity) (by positivity)
      _ = Ce * Cp * (s ^ 3 * ms * (r * mr)) := by ring
  have e1 : crossRadiusPref m r s * (r * s ^ 2 * Real.sqrt (Is * Ir)) = 2 * (Y * E) := t1
  have e2 : crossRadiusPref m r s * (K * (Real.sqrt (s ^ 3 * ICs) * Real.sqrt (r ^ 3 * ICr))) ≤
      2 * K * Cc * Bl * (Y * r) := by
    calc crossRadiusPref m r s * (K * (Real.sqrt (s ^ 3 * ICs) * Real.sqrt (r ^ 3 * ICr)))
        ≤ crossRadiusPref m r s * (K * (Cc * Lr * Real.sqrt (s ^ 3 * ms * (r ^ 3 * mr)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hK) hpref.le
      _ = K * Cc * Lr * (crossRadiusPref m r s * Real.sqrt (s ^ 3 * ms * (r ^ 3 * mr))) := by
          ring
      _ = K * Cc * (r * Lr) * (2 * r * Y) := by rw [t2]; ring
      _ ≤ K * Cc * Bl * (2 * r * Y) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrL (by positivity))
            (by positivity)
      _ = 2 * K * Cc * Bl * (Y * r) := by ring
  have e3 : crossRadiusPref m r s * (Z * (Real.sqrt (s ^ 3 * Ins) * Real.sqrt (r ^ 3 * In2))) ≤
      2 * Z * Real.sqrt (Ce * Cp) * (Y * r) := by
    calc crossRadiusPref m r s * (Z * (Real.sqrt (s ^ 3 * Ins) * Real.sqrt (r ^ 3 * In2)))
        ≤ crossRadiusPref m r s * (Z * (Real.sqrt (Ce * Cp) *
            Real.sqrt (s ^ 3 * ms * (r * mr)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hZ) hpref.le
      _ = Z * Real.sqrt (Ce * Cp) * (crossRadiusPref m r s * Real.sqrt (s ^ 3 * ms * (r * mr))) := by
          ring
      _ = 2 * Z * Real.sqrt (Ce * Cp) * (Y * r) := by rw [t3]; ring
  have hsum : crossRadiusPref m r s * (Cpair * (r * s ^ 2 * Real.sqrt (Is * Ir) +
        K * (Real.sqrt (s ^ 3 * ICs) * Real.sqrt (r ^ 3 * ICr)) +
        Z * (Real.sqrt (s ^ 3 * Ins) * Real.sqrt (r ^ 3 * In2)))) =
      Cpair * (crossRadiusPref m r s * (r * s ^ 2 * Real.sqrt (Is * Ir)) +
        crossRadiusPref m r s * (K * (Real.sqrt (s ^ 3 * ICs) * Real.sqrt (r ^ 3 * ICr))) +
        crossRadiusPref m r s * (Z * (Real.sqrt (s ^ 3 * Ins) * Real.sqrt (r ^ 3 * In2)))) := by
    ring
  rw [hsum]
  have hmain : crossRadiusPref m r s * (r * s ^ 2 * Real.sqrt (Is * Ir)) +
        crossRadiusPref m r s * (K * (Real.sqrt (s ^ 3 * ICs) * Real.sqrt (r ^ 3 * ICr))) +
        crossRadiusPref m r s * (Z * (Real.sqrt (s ^ 3 * Ins) * Real.sqrt (r ^ 3 * In2))) ≤
      2 * (1 + K * Cc * Bl + Z * Real.sqrt (Ce * Cp)) * (Y * (E + r)) := by
    rw [e1]
    have p1 : 0 ≤ K * Cc * Bl * (Y * E) := by positivity
    have p2 : 0 ≤ Z * Real.sqrt (Ce * Cp) * (Y * E) := by positivity
    have p3 : 0 ≤ Y * r := by positivity
    nlinarith [e2, e3, p1, p2, p3]
  calc _ ≤ Cpair * (2 * (1 + K * Cc * Bl + Z * Real.sqrt (Ce * Cp)) * (Y * (E + r))) :=
        mul_le_mul_of_nonneg_left hmain hCpair
    _ = _ := by ring

end ThermalCrystals.Ground
