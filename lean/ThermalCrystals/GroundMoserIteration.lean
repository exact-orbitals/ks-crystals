import ThermalCrystals.Defs

open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace ThermalCrystals.Moser

/-- A moment root for a nonnegative representative, also at exponents below one. -/
def momentRoot (f : Cell → ℝ) (s : ℝ) : ℝ := (∫ x, f x ^ s ∂μcell) ^ (1 / s)

theorem momentRoot_eq_lpNorm {f : Cell → ℝ} {p : ℝ} (hp : 0 < p)
    (hm : AEStronglyMeasurable f μcell) (hf : ∀ᵐ x ∂μcell, 0 ≤ f x) :
    momentRoot f p = lpNorm f (ENNReal.ofReal p) μcell := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) ENNReal.ofReal_ne_top hm,
    ENNReal.toReal_ofReal hp.le, momentRoot, one_div]
  congr 1
  apply integral_congr_ae
  filter_upwards [hf] with x hx
  rw [Real.norm_of_nonneg hx]

def smallPower (k : ℕ) : ℝ := 2 / (3:ℝ) ^ (k+1)

theorem smallPower_pos (k : ℕ) : 0 < smallPower k := by unfold smallPower; positivity

theorem three_mul_smallPower_succ (k : ℕ) : 3 * smallPower (k+1) = smallPower k := by
  unfold smallPower
  rw [pow_succ (3:ℝ) (k+1)]
  ring

theorem smallPower_le_two_thirds (k : ℕ) : smallPower k ≤ 2/3 := by
  unfold smallPower
  have h : (1:ℝ) ≤ 3^k := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3)
  rw [pow_succ]
  apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
  linarith

/-- The finite positive iteration uses only powers at most 2/3. -/
theorem finite_positive_iteration (z : Cell → ℝ) (A : ℕ → ℝ) (hA : ∀ j, 0 ≤ A j) (k : ℕ)
    (hstep : ∀ j ≤ k, momentRoot z (3 * smallPower j) ≤ A j * momentRoot z (smallPower j)) :
    momentRoot z 2 ≤ (∏ j ∈ Finset.range (k+1), A j) * momentRoot z (smallPower k) := by
  induction k with
  | zero =>
    have h := hstep 0 (by omega)
    rw [show 3 * smallPower 0 = 2 by norm_num [smallPower]] at h
    simpa only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul] using h
  | succ k ih =>
    have h₁ := ih fun j hj => hstep j (by omega)
    have h₂ := hstep (k+1) (by omega)
    rw [three_mul_smallPower_succ] at h₂
    rw [Finset.prod_range_succ, mul_assoc]
    exact h₁.trans (mul_le_mul_of_nonneg_left h₂ (Finset.prod_nonneg fun j _ => hA j))

private def logBudget (C t b : ℝ) : ℝ := |Real.log C| + t * Real.log (1+b) + t * Real.log 3

/-- Uniform upper bound for the full product of the iteration factors. -/
def inverseConstant (C t b : ℝ) : ℝ := Real.exp (3 * (logBudget C t b / b))

private theorem logBudget_nonneg {C t b : ℝ} (ht : 0 ≤ t) (hb : 0 < b) :
    0 ≤ logBudget C t b := by
  unfold logBudget
  have := Real.log_nonneg (show 1 ≤ 1+b by linarith)
  have := Real.log_nonneg (show (1:ℝ) ≤ 3 by norm_num)
  positivity

private theorem factor_le {C t b : ℝ} (hC : 0 < C) (ht : 0 ≤ t) (hb : 0 < b) (k : ℕ) :
    (C * (1+b*3^k)^t) ^ (1 / (b*3^k)) ≤
      Real.exp ((logBudget C t b / b) * (2/3:ℝ)^k) := by
  have hpow : (1:ℝ) ≤ 3^k := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3)
  have hp : 0 < 1 + b * 3^k := by positivity
  have hl := Real.log_le_log hp (show 1+b*3^k ≤ (1+b)*3^k by nlinarith)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hl
  have hB := logBudget_nonneg (C := C) ht hb
  have ht3 : 0 ≤ t * Real.log 3 := mul_nonneg ht (Real.log_nonneg (by norm_num))
  have ht1 : 0 ≤ t * Real.log (1+b) := mul_nonneg ht (Real.log_nonneg (by linarith))
  have hk : (k:ℝ)+1 ≤ (2:ℝ)^k := by exact_mod_cast (Nat.succ_le_of_lt k.lt_two_pow_self)
  have hlog : Real.log (C * (1+b*3^k)^t) ≤ logBudget C t b * 2^k := by
    rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hp _).ne', Real.log_rpow hp]
    calc
      _ ≤ |Real.log C| + t * (Real.log (1+b) + k * Real.log 3) :=
        add_le_add (le_abs_self _) (mul_le_mul_of_nonneg_left hl ht)
      _ ≤ logBudget C t b * (k+1) := by
        unfold logBudget
        nlinarith [mul_nonneg (show (0:ℝ)≤k by positivity) (add_nonneg (abs_nonneg (Real.log C)) ht1)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hk hB
  rw [Real.rpow_def_of_pos (mul_pos hC (Real.rpow_pos_of_pos hp _))]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ (logBudget C t b * 2^k) * (1/(b*3^k)) := mul_le_mul_of_nonneg_right hlog (by positivity)
    _ = _ := by rw [div_pow]; ring

theorem inverse_moment_iteration {f : Cell → ℝ} {C t b : ℝ} (hC : 0 < C) (ht : 0 ≤ t)
    (hb : 0 < b) (hf : ∀ᵐ x ∂μcell, 0 ≤ f x)
    (hstep : ∀ k : ℕ, let p := b * 3^k
      momentRoot f (3*p) ≤ (C*(1+p)^t)^(1/p) * momentRoot f p) (k : ℕ) :
    momentRoot f (b*3^k) ≤ inverseConstant C t b * momentRoot f b := by
  let a := logBudget C t b / b
  have ha : 0 ≤ a := div_nonneg (logBudget_nonneg ht hb) hb.le
  have hn (s : ℝ) : 0 ≤ momentRoot f s := Real.rpow_nonneg
    (integral_nonneg_of_ae (hf.mono fun _ hx => Real.rpow_nonneg hx _)) _
  have hind (n : ℕ) : momentRoot f (b*3^n) ≤ Real.exp (3*a*(1-(2/3:ℝ)^n))*momentRoot f b := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show b*(3:ℝ)^(n+1) = 3*(b*3^n) by rw [pow_succ]; ring]
      refine (hstep n).trans ?_
      calc
        _ ≤ Real.exp (a*(2/3:ℝ)^n) * (Real.exp (3*a*(1-(2/3:ℝ)^n))*momentRoot f b) :=
          mul_le_mul (factor_le hC ht hb n) ih (hn _) (Real.exp_nonneg _)
        _ = _ := by rw [← mul_assoc, ← Real.exp_add, pow_succ]; congr 2; ring
  apply (hind k).trans
  apply mul_le_mul_of_nonneg_right _ (hn _)
  apply Real.exp_le_exp.mpr
  change 3*a*(1-(2/3:ℝ)^k) ≤ 3*a
  nlinarith [mul_nonneg ha (show (0:ℝ)≤(2/3:ℝ)^k by positivity)]

end ThermalCrystals.Moser
