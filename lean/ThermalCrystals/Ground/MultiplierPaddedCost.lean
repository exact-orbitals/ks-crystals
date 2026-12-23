module

public import ThermalCrystals.Ground.MultiplierGradients

/-! # The spectator and chart localization cost on the next physical mask -/

@[expose] public noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace ThermalCrystals.Ground.ColumnRegularity


/-- The sum of the absolute value and absolute derivative of a scalar factor. -/
private def envelope (p : ℝ → ℝ) (x : ℝ) := |p x| + |deriv p x|

private theorem value_abs (t : FieldTest) (b : Bool) (m s : ℝ) :
    |t.value b m s| ≤ envelope t.p (Real.log (fieldBracket m))*envelope t.q (Real.log s) := by
  have r : |m/fieldBracket m| ≤ 1 := by
    rw [abs_div, abs_of_pos (zero_lt_one.trans_le (bracket_bounds m).1), div_le_one (zero_lt_one.trans_le (bracket_bounds m).1)]
    exact (bracket_bounds m).2
  have h : |if b then m/fieldBracket m else 1| ≤ 1 := by cases b <;> simp [r]
  rw [FieldTest.value,abs_mul,abs_mul]
  apply mul_le_mul _ (le_add_of_nonneg_right (abs_nonneg _)) (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))
  exact (mul_le_of_le_one_left (abs_nonneg _) h).trans (le_add_of_nonneg_right (abs_nonneg _))

private theorem value_diff (t : FieldTest) (b : Bool) {m s : ℝ → ℝ} {dm ds : ℝ}
    (hm : HasDerivAt m dm 0) (hs : HasDerivAt s ds 0) (hs₀ : 1 ≤ s 0) :
    DifferentiableAt ℝ (fun x => t.value b (m x) (s x)) 0 := by
  obtain ⟨d,hd,_⟩ := derivative_field_factors t b (m 0)
  exact ((hd.comp 0 hm).differentiableAt.mul ((t.q_smooth.differentiable (by simp) _).comp 0
    (hs.log (zero_lt_one.trans_le hs₀).ne').differentiableAt))

/-- The cost of the product mask and truncated signed/unsigned field test.
The index set contains every spectator or chart derivative; the numerical constant
does not depend on its size or on the truncation. -/
theorem FieldTest.padded_cost {ι : Type*} [Fintype ι] (t : FieldTest) (b : Bool)
    {m s mask : ι → ℝ → ℝ} {dm ds dmask : ι → ℝ} {m₀ s₀ χ χ' A D : ℝ}
    (hs1 : 1 ≤ s₀) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hm₀ : ∀ i, m i 0=m₀) (hs₀ : ∀ i, s i 0=s₀) (hχ : ∀ i, mask i 0=χ)
    (hm : ∀ i, HasDerivAt (m i) (dm i) 0) (hs : ∀ i, HasDerivAt (s i) (ds i) 0)
    (hmask : ∀ i, HasDerivAt (mask i) (dmask i) 0)
    (pad : χ^2 ≤ χ'^2) (dc : ∑ i, (dmask i)^2 ≤ A*χ'^2)
    (fm : ∑ i, (dm i)^2 ≤ D*s₀) (fs : ∑ i, (ds i)^2 ≤ D*s₀) :
    (χ*t.value b m₀ s₀)^2 + ∑ i, (deriv (fun x => mask i x*t.value b (m i x) (s i x)) 0)^2 ≤
      (1+2*A+8*D)*χ'^2*s₀*(|t.p (Real.log (fieldBracket m₀))|+|deriv t.p (Real.log (fieldBracket m₀))|)^2*
        (|t.q (Real.log s₀)|+|deriv t.q (Real.log s₀)|)^2 := by
  let v := t.value b m₀ s₀
  let P := envelope t.p (Real.log (fieldBracket m₀))
  let Q := envelope t.q (Real.log s₀)
  let dv := fun i => deriv (fun x => t.value b (m i x) (s i x)) 0
  have vv : v^2 ≤ P^2*Q^2 := by
    simpa only [sq_abs,mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (value_abs t b m₀ s₀) 2
  have gg : ∑ i, (dv i)^2 ≤ 4*D*s₀*P^2*Q^2 := t.gradient_sq b hs1 hm₀ hs₀ hm hs fm fs
  have dsq (i : ι) : (deriv (fun x => mask i x*t.value b (m i x) (s i x)) 0)^2 ≤
      2*v^2*(dmask i)^2+2*χ^2*(dv i)^2 := by
    rw [deriv_fun_mul (hmask i).differentiableAt (value_diff t b (hm i) (hs i) (by rw [hs₀];exact hs1)),
      (hmask i).deriv,hχ i,hm₀ i,hs₀ i]
    change (dmask i*v+χ*dv i)^2 ≤ _
    nlinarith only [sq_nonneg (dmask i*v-χ*dv i)]
  have sm := Finset.sum_le_sum (s := Finset.univ) (fun i _ => dsq i)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at sm
  have hχ' := sq_nonneg χ'
  have sv := mul_nonneg (sq_nonneg P) (sq_nonneg Q)
  have vm := mul_le_mul pad vv (sq_nonneg v) hχ'
  have sd := mul_le_mul_of_nonneg_left dc (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sq_nonneg v))
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left vv (by norm_num : (0:ℝ) ≤ 2)) (mul_nonneg hA hχ')
  have hd := mul_le_mul_of_nonneg_left gg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sq_nonneg χ))
  have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left pad (by norm_num : (0:ℝ) ≤ 2))
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hD) (zero_le_one.trans hs1)) (sq_nonneg P)) (sq_nonneg Q))
  have hv := mul_le_mul_of_nonneg_right hs1 (mul_nonneg hχ' sv)
  have hmaskbase := mul_le_mul_of_nonneg_left hv (show 0 ≤ 1+2*A by positivity)
  change (χ*v)^2+_ ≤ (1+2*A+8*D)*χ'^2*s₀*P^2*Q^2
  nlinarith only [sm,vm,sd,h₂,hd,h₃,hmaskbase]

end ThermalCrystals.Ground.ColumnRegularity
