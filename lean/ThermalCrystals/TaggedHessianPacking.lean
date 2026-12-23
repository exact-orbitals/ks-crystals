module

public import ThermalCrystals.TaggedHessianAnchorGrid

/-! # Bounds for the radius of the small balls -/

@[expose] public noncomputable section
namespace ThermalCrystals.Interacting.TaggedHessian
/-- The inverse volume of a small ball divided by the number `J` of balls is at most `24³ h⁻³`,
and the fourth power of the inverse radius is at most `24⁴ h⁻⁴ J^{4/3}`. -/
theorem anchorRadius_cost {J : ℕ} (hJ : 0 < J) {h : ℝ} (hh : 0 < h) :
    (anchorRadius J h)⁻¹^3/(J:ℝ) ≤ 24^3*h⁻¹^3 ∧
    (anchorRadius J h)⁻¹^4 ≤ 24^4*h⁻¹^4*(J:ℝ)^(4/3:ℝ) := by
  let a := (J:ℝ)^(1/3:ℝ)
  have hj : 1 ≤ (J:ℝ) := by exact_mod_cast hJ
  have a1 : 1 ≤ a := Real.one_le_rpow hj (by norm_num)
  have bd : (boxModeSide J:ℝ) ≤ 2*a := by
    have e : (boxModeSide J:ℝ) < a+1 := Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg J) _)
    linarith
  have price : (anchorRadius J h)⁻¹ ≤ 24*h⁻¹*a := by
    rw [anchorRadius,inv_div,div_eq_mul_inv]
    nlinarith [mul_le_mul_of_nonneg_right bd (inv_nonneg.mpr hh.le)]
  have hz : 0 ≤ (anchorRadius J h)⁻¹ := by unfold anchorRadius; positivity
  have p3 : a^3=J := by
    dsimp only [a]
    rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity : 0≤(J:ℝ))]
    norm_num
  have p4 : a^4=(J:ℝ)^(4/3:ℝ) := by
    dsimp only [a]
    rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity : 0≤(J:ℝ))]
    congr 1; norm_num
  have hp := pow_le_pow_left₀ hz price 3
  have hq := pow_le_pow_left₀ hz price 4
  simp only [mul_pow,p3,p4] at hp hq
  exact ⟨(div_le_iff₀ (by positivity : 0<(J:ℝ))).mpr hp,hq⟩
end ThermalCrystals.Interacting.TaggedHessian
