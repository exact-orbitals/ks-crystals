module

public import ThermalCrystals.Ground.GaussianMass

/-!
# A logarithmic bound for the number of electrons

If `q ≤ C (1 + K)² + (C / M) exp (-c K ^ s)` for every `K ≥ 0`, then
`q ≤ C' (1 + log (B / M)) ^ (2 / s)` for every `B ≥ max(M, 1)`. The constant
`C' = countLogConstant C c s` depends on `C`, `c` and `s` only, and not on `q`, `M` and `B`.
-/

@[expose] public noncomputable section

namespace ThermalCrystals.Ground

/-- The constant `C ((1 + max(1, 1/c)^(1/s))² + 1)` in the logarithmic bound. -/
def countLogConstant (C c s : ℝ) : ℝ :=
  C * ((1 + (max 1 c⁻¹) ^ (1 / s)) ^ 2 + 1)

/-- The constant is nonnegative if `C` is. -/
theorem countLogConstant_nonneg {C : ℝ} (hC : 0 ≤ C) (c s : ℝ) :
    0 ≤ countLogConstant C c s := by
  have hA : (0 : ℝ) ≤ max 1 c⁻¹ := zero_le_one.trans (le_max_left _ _)
  have hAs : 0 ≤ (max 1 c⁻¹) ^ (1 / s) := Real.rpow_nonneg hA _
  unfold countLogConstant
  positivity

/-- **The logarithmic bound with its constant.** The proof uses the hypothesis at
`K = (log (B / M) / c) ^ (1 / s)`. -/
theorem count_log_bound_explicit {q M B C c s : ℝ} (hM : 0 < M) (hMB : M ≤ B) (hB : 1 ≤ B)
    (hC : 0 ≤ C) (hc : 0 < c) (hs : 0 < s)
    (hq : ∀ K : ℝ, 0 ≤ K →
      q ≤ C * (1 + K) ^ 2 + (C / M) * Real.exp (-c * K ^ s)) :
    q ≤ countLogConstant C c s * (1 + Real.log (B / M)) ^ (2 / s) := by
  have hBM : 1 ≤ B / M := (one_le_div hM).2 hMB
  have hBM0 : 0 < B / M := zero_lt_one.trans_le hBM
  let L : ℝ := Real.log (B / M)
  have hL : 0 ≤ L := Real.log_nonneg hBM
  let A : ℝ := max 1 c⁻¹
  have hA : 1 ≤ A := le_max_left _ _
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hcA : c⁻¹ ≤ A := le_max_right _ _
  let K : ℝ := (L / c) ^ (1 / s)
  have hK0 : 0 ≤ K := Real.rpow_nonneg (div_nonneg hL hc.le) _
  let P : ℝ := (1 + L) ^ (1 / s)
  have hP1 : 1 ≤ P := by
    dsimp [P]
    exact Real.one_le_rpow (by linarith) (by positivity)
  have hKs : K ^ s = L / c := by
    dsimp [K]
    rw [← Real.rpow_mul (div_nonneg hL hc.le)]
    have his : 1 / s * s = 1 := by field_simp
    rw [his, Real.rpow_one]
  have hexp : Real.exp (-c * K ^ s) = M / B := by
    rw [hKs]
    have hcL : -c * (L / c) = -L := by field_simp
    rw [hcL, Real.exp_neg]
    dsimp [L]
    rw [Real.exp_log hBM0]
    field_simp
  have hKle : K ≤ A ^ (1 / s) * P := by
    have hbase : L / c ≤ A * (1 + L) := by
      calc
        L / c = L * c⁻¹ := by ring
        _ ≤ L * A := mul_le_mul_of_nonneg_left hcA hL
        _ ≤ A * (1 + L) := by nlinarith [mul_nonneg hA0 hL]
    calc
      K ≤ (A * (1 + L)) ^ (1 / s) := by
        dsimp [K]
        exact Real.rpow_le_rpow (div_nonneg hL hc.le) hbase (by positivity)
      _ = A ^ (1 / s) * P := by
        dsimp [P]
        exact Real.mul_rpow hA0 (by positivity)
  have hadd : 1 + K ≤ (1 + A ^ (1 / s)) * P := by
    calc
      1 + K ≤ P + A ^ (1 / s) * P := add_le_add hP1 hKle
      _ = (1 + A ^ (1 / s)) * P := by ring
  have hP2 : P ^ 2 = (1 + L) ^ (2 / s) := by
    dsimp [P]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  have hsq : (1 + K) ^ 2 ≤ (1 + A ^ (1 / s)) ^ 2 * (1 + L) ^ (2 / s) := by
    calc
      (1 + K) ^ 2 ≤ ((1 + A ^ (1 / s)) * P) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hadd 2
      _ = (1 + A ^ (1 / s)) ^ 2 * (1 + L) ^ (2 / s) := by rw [mul_pow, hP2]
  have hP2one : 1 ≤ (1 + L) ^ (2 / s) :=
    Real.one_le_rpow (by linarith) (by positivity)
  have hhigh : (C / M) * Real.exp (-c * K ^ s) ≤ C * (1 + L) ^ (2 / s) := by
    rw [hexp]
    have hCB : C / M * (M / B) ≤ C := by
      have hB0 : 0 < B := zero_lt_one.trans_le hB
      have heq : C / M * (M / B) = C / B := by field_simp
      rw [heq]
      exact (div_le_iff₀ hB0).2 (by nlinarith [mul_nonneg hC (sub_nonneg.mpr hB)])
    exact hCB.trans (by nlinarith [mul_nonneg hC (sub_nonneg.mpr hP2one)])
  calc
    q ≤ C * (1 + K) ^ 2 + (C / M) * Real.exp (-c * K ^ s) := hq K hK0
    _ ≤ C * ((1 + A ^ (1 / s)) ^ 2 * (1 + L) ^ (2 / s)) + C * (1 + L) ^ (2 / s) :=
      add_le_add (mul_le_mul_of_nonneg_left hsq hC) hhigh
    _ = countLogConstant C c s * (1 + Real.log (B / M)) ^ (2 / s) := by
      simp only [countLogConstant, A, L]
      ring

/-- **The logarithmic bound with one constant for all `q`, `M` and `B`.** -/
theorem count_log_bound_uniform :
    ∀ C c s : ℝ, 0 ≤ C → 0 < c → 1 < s → ∃ C' ≥ (0 : ℝ), ∀ q M B : ℝ,
      0 < M → M ≤ B → 1 ≤ B →
      (∀ K : ℝ, 0 ≤ K → q ≤ C * (1 + K) ^ 2 + (C / M) * Real.exp (-c * K ^ s)) →
      q ≤ C' * (1 + Real.log (B / M)) ^ (2 / s) := by
  intro C c s hC hc hs
  exact ⟨countLogConstant C c s, countLogConstant_nonneg hC c s, fun _ _ _ hM hMB hB hq =>
    count_log_bound_explicit hM hMB hB hC hc (zero_lt_one.trans hs) hq⟩

end ThermalCrystals.Ground
