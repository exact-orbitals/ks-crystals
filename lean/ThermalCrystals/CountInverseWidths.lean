module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Tactic

/-! # Sums of inverse radii -/

@[expose] public noncomputable section
open Finset

namespace ThermalCrystals.RadialCountCutoff

/-- The sums of the powers `-6/5` and `-1` of the radii of the smeared charges. The first is used
for the kinetic energy of the new orbitals. The second bounds the self energy; its factor `n^{1/6}`
comes from Hölder's inequality. -/
theorem inverse_width_costs {n : ℕ} (a : Fin n → ℝ) {r ℓ : ℝ} (hℓ : 0 < ℓ) (hr : ℓ ≤ r)
    (gap : ∀ i, ℓ/2 ≤ a i) (cap : (n : ℝ) ≤ r/ℓ)
    (budget : (∑ i, (2*a i/ℓ)^(-(6/5):ℝ)) ≤ 1+n*(r/ℓ)^(-(6/5):ℝ)) :
    (∑ i, (a i)^(-(6/5):ℝ)) ≤ 2*(2/ℓ)^(6/5:ℝ) ∧
    (∑ i, (a i)⁻¹) ≤ (n:ℝ)^(1/6:ℝ)*(2:ℝ)^(5/6:ℝ)*(2/ℓ) := by
  let Z := 2/ℓ
  have zp : 0 < Z := div_pos zero_lt_two hℓ
  have pos i : 0 < a i := (half_pos hℓ).trans_le (gap i)
  have ts : 1 ≤ r/ℓ := (one_le_div hℓ).mpr hr
  have tp := zero_lt_one.trans_le ts
  have inv : (r/ℓ)^(-(6/5):ℝ) ≤ (r/ℓ)⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le ts (by norm_num)
  have small : (n:ℝ)*(r/ℓ)^(-(6/5):ℝ) ≤ 1 :=
    (mul_le_mul cap inv (Real.rpow_nonneg tp.le _) tp.le).trans_eq (mul_inv_cancel₀ tp.ne')
  have accept : (∑ i, (Z*a i)^(-(6/5):ℝ)) ≤ 2 := by
    have h := budget.trans (by linarith only [small] : 1 + (n:ℝ)*(r/ℓ)^(-(6/5):ℝ) ≤ 2)
    simpa only [Z, mul_div_right_comm] using h
  have mass {p : ℝ} : (∑ i, (a i)^(-p)) = Z^p * ∑ i, (Z*a i)^(-p) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [Real.mul_rpow zp.le (pos i).le, Real.rpow_neg zp.le, ← mul_assoc,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos zp p).ne', one_mul]
  have sixth' : (∑ i, (a i)^(-(6/5):ℝ)) ≤ 2*Z^(6/5:ℝ) := by
    rw [mass, mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left accept (Real.rpow_nonneg zp.le _)
  refine ⟨sixth', ?_⟩
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg univ
    (f := fun i => (a i)⁻¹) (by norm_num : 1 ≤ (6/5 : ℝ)) (fun i _ => (inv_pos.mpr (pos i)).le)
  simp only [card_univ, Fintype.card_fin, Real.inv_rpow (pos _).le, ← Real.rpow_neg (pos _).le] at h
  have n0 : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have mean := h.trans (mul_le_mul_of_nonneg_left sixth' (Real.rpow_nonneg n0 _))
  have bound := Real.rpow_le_rpow (Real.rpow_nonneg (sum_nonneg fun i _ => (inv_pos.mpr (pos i)).le) _)
    mean (by norm_num : 0 ≤ (5/6:ℝ))
  rw [← Real.rpow_mul (sum_nonneg fun i _ => (inv_pos.mpr (pos i)).le),
    show (6/5:ℝ)*(5/6)=1 by norm_num, Real.rpow_one,
    Real.mul_rpow (Real.rpow_nonneg n0 _) (mul_nonneg zero_le_two (Real.rpow_nonneg zp.le _)),
    Real.mul_rpow zero_le_two (Real.rpow_nonneg zp.le _), ← Real.rpow_mul n0, ← Real.rpow_mul zp.le,
    show ((6/5:ℝ)-1)*(5/6) = 1/6 by norm_num,
    show (6/5:ℝ)*(5/6)=1 by norm_num, Real.rpow_one] at bound
  simpa only [mul_assoc] using bound

end ThermalCrystals.RadialCountCutoff
