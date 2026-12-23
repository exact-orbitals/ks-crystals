module

public import ThermalCrystals.Ground.MultiplierForms

/-! # Spectator derivatives of the two localized field tests -/

@[expose] public noncomputable section
open scoped ContDiff
namespace ThermalCrystals.Ground.ColumnRegularity

theorem bracket_bounds (m : ℝ) : 1 ≤ fieldBracket m ∧ |m| ≤ fieldBracket m := by
  constructor <;> apply (Real.le_sqrt (by positivity) (by positivity)).mpr
  · nlinarith [sq_nonneg m]
  · simp [sq_abs]

private theorem bracket_deriv (m : ℝ) : HasDerivAt fieldBracket (m/fieldBracket m) m := by
  have hm : 0 < 1 + m^2 := by positivity
  have hd := ((hasDerivAt_const m 1).add ((hasDerivAt_id m).pow 2)).sqrt hm.ne'
  convert hd using 1
  · rfl
  · simp [fieldBracket]; ring

private theorem field_log_deriv (m : ℝ) :
    HasDerivAt (fun r => Real.log (fieldBracket r)) (m / (fieldBracket m)^2) m := by
  have hb := zero_lt_one.trans_le (bracket_bounds m).1
  convert (bracket_deriv m).log hb.ne' using 1
  ring

private theorem field_ratio_deriv (m : ℝ) :
    HasDerivAt (fun r => r / fieldBracket r) (1/(fieldBracket m)^3) m := by
  have hb := zero_lt_one.trans_le (bracket_bounds m).1
  have hE : (fieldBracket m)^2 = 1+m^2 := Real.sq_sqrt (by positivity)
  have h := (hasDerivAt_id m).div (bracket_deriv m) hb.ne'
  convert h using 1
  · rfl
  · change 1/fieldBracket m^3 = (1*fieldBracket m - m*(m/fieldBracket m)) / fieldBracket m^2
    field_simp
    nlinarith

/-- Multiplication by `M/⟨M⟩` on the second test exactly cancels the sign of the form
field. Both test functions and both derivatives are evaluated on the same coordinates. -/
def FieldTest.value (t : FieldTest) (signed : Bool) (m s : ℝ) : ℝ :=
  (if signed then m/fieldBracket m else 1) * t.p (Real.log (fieldBracket m)) * t.q (Real.log s)

theorem derivative_field_factors (t : FieldTest) (signed : Bool) (m : ℝ) :
    ∃ u : ℝ, HasDerivAt (fun x => (if signed then x/fieldBracket x else 1)*t.p (Real.log (fieldBracket x))) u m ∧
      |u| ≤ |t.p (Real.log (fieldBracket m))| + |deriv t.p (Real.log (fieldBracket m))| := by
  let R := fieldBracket m
  have hR : 1 ≤ R := (bracket_bounds m).1
  have hpos : 0 < R := zero_lt_one.trans_le hR
  have hM : |m| ≤ R := (bracket_bounds m).2
  have hrat : |m/R| ≤ 1 := by rw [abs_div,abs_of_pos hpos,div_le_one hpos]; exact hM
  have hlog : |m/R^2| ≤ 1 := by
    rw [abs_div,abs_of_pos (sq_pos_of_pos hpos),div_le_one (sq_pos_of_pos hpos)]
    exact hM.trans (by nlinarith [mul_nonneg hpos.le (sub_nonneg.mpr hR)])
  have ha := ((t.p_smooth.differentiable (by simp)) (Real.log (fieldBracket m))).hasDerivAt.comp m (field_log_deriv m)
  have hder : |deriv t.p (Real.log R) * (m/R^2)| ≤ |deriv t.p (Real.log R)| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hlog
  cases signed with
  | false =>
    refine ⟨_,by simpa [Function.comp_def] using ha,?_⟩
    exact hder.trans (le_add_of_nonneg_left (abs_nonneg _))
  | true =>
    have hm := (field_ratio_deriv m).mul ha
    refine ⟨_,hm,?_⟩
    apply (abs_add_le _ _).trans
    apply add_le_add
    · rw [abs_mul]
      apply mul_le_of_le_one_left (abs_nonneg _)
      change |1/R^3| ≤ 1
      rw [abs_of_nonneg (by positivity : 0 ≤ 1/R^3),div_le_one (by positivity)]
      exact one_le_pow₀ hR
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hrat).trans hder

/-- The physical derivative estimate on an arbitrary spectator slice. Summing over
spectator coordinates below preserves a constant independent of their number. -/
theorem FieldTest.directional_bound (t : FieldTest) (signed : Bool) {m s : ℝ → ℝ} {x dm ds : ℝ}
    (hm : HasDerivAt m dm x) (hs : HasDerivAt s ds x) (hs1 : 1 ≤ s x) :
    |deriv (fun r => t.value signed (m r) (s r)) x| ≤ (|dm|+|ds|)*
      (|t.p (Real.log (fieldBracket (m x)))|+|deriv t.p (Real.log (fieldBracket (m x)))|)*
      (|t.q (Real.log (s x))|+|deriv t.q (Real.log (s x))|) := by
  let p := t.p (Real.log (fieldBracket (m x)))
  let q := t.q (Real.log (s x))
  let P := |p|+|deriv t.p (Real.log (fieldBracket (m x)))|
  let Q := |q|+|deriv t.q (Real.log (s x))|
  have hp : |p| ≤ P := le_add_of_nonneg_right (abs_nonneg _)
  have hq : |q| ≤ Q := le_add_of_nonneg_right (abs_nonneg _)
  obtain ⟨u,hu,hub⟩ := derivative_field_factors t signed (m x)
  have hqder := ((t.q_smooth.differentiable (by simp)) (Real.log (s x))).hasDerivAt.comp x
    (hs.log (zero_lt_one.trans_le hs1).ne')
  have h := (hu.comp x hm).mul hqder
  have he : deriv (fun r => t.value signed (m r) (s r)) x =
      u*dm*q + ((if signed then m x/fieldBracket (m x) else 1)*p) *
        (deriv t.q (Real.log (s x))*(ds/s x)) := by
    exact h.deriv
  have hratio : |if signed then m x/fieldBracket (m x) else 1| ≤ 1 := by
    cases signed <;> simp only [Bool.false_eq_true,↓reduceIte,abs_one,le_rfl]
    rw [abs_div,abs_of_pos (zero_lt_one.trans_le (bracket_bounds _).1),div_le_one (zero_lt_one.trans_le (bracket_bounds _).1)]
    exact (bracket_bounds _).2
  have hq' : |deriv t.q (Real.log (s x))| ≤ Q := le_add_of_nonneg_left (abs_nonneg _)
  have hD : |ds/s x| ≤ |ds| := by
    rw [abs_div,abs_of_pos (zero_lt_one.trans_le hs1)]
    exact div_le_self (abs_nonneg _) hs1
  rw [he]
  apply (abs_add_le _ _).trans
  simp only [abs_mul]
  change _ ≤ (|dm|+|ds|)*P*Q
  calc _ ≤ P * |dm| * Q + P*(Q*|ds|) := by
            apply add_le_add
            · exact mul_le_mul (mul_le_mul_of_nonneg_right hub (abs_nonneg _)) hq
                (abs_nonneg _) (mul_nonneg (le_trans (abs_nonneg _) hp) (abs_nonneg _))
            · apply mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) hratio).trans hp)
                (mul_le_mul hq' hD (abs_nonneg _) (le_trans (abs_nonneg _) hq))
                (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (le_trans (abs_nonneg _) hp)
       _ = _ := by ring

/-- Summed field and count gradient estimates yield a dimension-independent localization cost for
both signed and unsigned tests. The curves are the spectator coordinate slices. -/
theorem FieldTest.gradient_sq {ι : Type*} [Fintype ι] (t : FieldTest) (signed : Bool)
    {m s : ι → ℝ → ℝ} {dm ds : ι → ℝ} {m₀ s₀ C : ℝ} (hs1 : 1 ≤ s₀)
    (hm₀ : ∀ i, m i 0 = m₀) (hs₀ : ∀ i, s i 0 = s₀)
    (hm : ∀ i, HasDerivAt (m i) (dm i) 0) (hs : ∀ i, HasDerivAt (s i) (ds i) 0)
    (hgM : ∑ i, (dm i)^2 ≤ C*s₀) (hgS : ∑ i, (ds i)^2 ≤ C*s₀) :
    (∑ i, (deriv (fun r => t.value signed (m i r) (s i r)) 0)^2) ≤
      4*C*s₀*(|t.p (Real.log (fieldBracket m₀))|+|deriv t.p (Real.log (fieldBracket m₀))|)^2*
        (|t.q (Real.log s₀)|+|deriv t.q (Real.log s₀)|)^2 := by
  let P := |t.p (Real.log (fieldBracket m₀))|+|deriv t.p (Real.log (fieldBracket m₀))|
  let Q := |t.q (Real.log s₀)|+|deriv t.q (Real.log s₀)|
  change _ ≤ 4*C*s₀*P^2*Q^2
  calc _ ≤ ∑ i, (2*((dm i)^2+(ds i)^2))*P^2*Q^2 := by
            apply Finset.sum_le_sum
            intro i _
            have h := t.directional_bound signed (hm i) (hs i) (by rw [hs₀]; exact hs1)
            rw [hm₀,hs₀] at h
            have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
            simp only [sq_abs,mul_pow] at h'
            apply h'.trans
            apply mul_le_mul_of_nonneg_right _ (sq_nonneg Q)
            apply mul_le_mul_of_nonneg_right _ (sq_nonneg P)
            nlinarith [sq_nonneg (|dm i|-|ds i|),sq_abs (dm i),sq_abs (ds i)]
       _ ≤ _ := by
            simp only [←Finset.sum_mul,←Finset.mul_sum,Finset.sum_add_distrib]
            apply mul_le_mul_of_nonneg_right _ (sq_nonneg Q)
            apply mul_le_mul_of_nonneg_right _ (sq_nonneg P)
            linarith

end ThermalCrystals.Ground.ColumnRegularity
