import ThermalCrystals.Ground.CrossRadiusHilbert

/-!
# Cross-radius integration of the derivative pairing bound (abstract form)

From the pairing bound (a) at radii `t ≤ s`, with `A ≤ Ā` and the energy density `f = e / t`
integrable, `‖U r - U s‖²` and `|‖U s‖² - ‖U r‖²|` are at most `4 C Ā (∫_r^s e/t + e(s) + s)`.
-/

noncomputable section

open MeasureTheory Set intervalIntegral
open scoped InnerProductSpace

namespace ThermalCrystals.Ground

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem norm_inner_real_smul_right (x y : H) {t : ℝ} (ht : 0 < t) :
    ‖⟪x, t • y⟫_ℂ‖ = t * ‖⟪x, y⟫_ℂ‖ := by
  rw [← Complex.coe_smul, inner_smul_right, norm_mul]
  simp [abs_of_pos ht]

theorem pair_bound_of_pairing {U U' : ℝ → H} {A e : ℝ → ℝ} {C Ā r s : ℝ} (hr : 0 < r)
    (hrs : r < s) (hU : ∀ t ∈ Icc r s, HasDerivAt U (U' t) t)
    (hA : ∀ t ∈ Icc r s, 0 ≤ A t ∧ A t ≤ Ā) (he : ∀ t ∈ Icc r s, 0 ≤ e t) (hC : 0 ≤ C)
    (hint : IntervalIntegrable (fun t => e t / t) volume r s)
    (ha1 : ∀ t ∈ Icc r s, ‖⟪U t, t • U' t⟫_ℂ‖ ≤
      C * Real.sqrt (A t * A t) * (Real.sqrt (t / t) * Real.sqrt (e t * e t) + t))
    (ha2 : ∀ t ∈ Icc r s, ‖⟪U s, t • U' t⟫_ℂ‖ ≤
      C * Real.sqrt (A t * A s) * (Real.sqrt (t / s) * Real.sqrt (e t * e s) + t)) :
    |‖U s‖ ^ 2 - ‖U r‖ ^ 2| ≤ 4 * C * Ā * ((∫ t in r..s, e t / t) + e s + s) ∧
    ‖U r - U s‖ ^ 2 ≤ 4 * C * Ā * ((∫ t in r..s, e t / t) + e s + s) := by
  have hs : 0 < s := hr.trans hrs
  have hĀ : 0 ≤ Ā := (hA s ⟨hrs.le, le_rfl⟩).1.trans (hA s ⟨hrs.le, le_rfl⟩).2
  set f : ℝ → ℝ := fun t => e t / t with hf
  have hf0 : ∀ t ∈ Icc r s, 0 ≤ f t := fun t ht =>
    div_nonneg (he t ht) (hr.le.trans ht.1)
  have hF0 : 0 ≤ ∫ t in r..s, f t :=
    intervalIntegral.integral_nonneg hrs.le fun t ht => hf0 t ⟨ht.1, ht.2⟩
  have hfs : f s = e s / s := rfl
  have hCĀ : 0 ≤ C * Ā := mul_nonneg hC hĀ
  set g₁ : ℝ → ℝ := fun t => C * Ā * (f t + 1) with hg₁
  set g₂ : ℝ → ℝ := fun t => C * Ā * ((f t + f s) * (1 / 2) + 1) with hg₂
  have hg₁i : IntervalIntegrable g₁ volume r s := (hint.add intervalIntegrable_const).const_mul _
  have hg₂i : IntervalIntegrable g₂ volume r s :=
    (((hint.add intervalIntegrable_const).mul_const (1 / 2 : ℝ)).add intervalIntegrable_const).const_mul _
  have b1 : ∀ t ∈ Icc r s, ‖⟪U t, U' t⟫_ℂ‖ ≤ g₁ t := by
    intro t ht
    have ht0 : 0 < t := hr.trans_le ht.1
    have h := ha1 t ht
    rw [norm_inner_real_smul_right _ _ ht0] at h
    rw [Real.sqrt_mul_self (hA t ht).1, div_self ht0.ne', Real.sqrt_one,
      Real.sqrt_mul_self (he t ht), one_mul] at h
    have h2 : ‖⟪U t, U' t⟫_ℂ‖ ≤ C * A t * (e t + t) / t := by
      rw [le_div_iff₀ ht0]; linarith
    refine h2.trans ?_
    simp only [hg₁, hf]
    rw [div_le_iff₀ ht0]
    have : C * Ā * (e t / t + 1) * t = C * Ā * (e t + t) := by field_simp
    rw [this]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hA t ht).2 hC) le_rfl
      (add_nonneg (he t ht) ht0.le) hCĀ
  have b2 : ∀ t ∈ Icc r s, ‖⟪U s, U' t⟫_ℂ‖ ≤ g₂ t := by
    intro t ht
    have ht0 : 0 < t := hr.trans_le ht.1
    have h := ha2 t ht
    rw [norm_inner_real_smul_right _ _ ht0] at h
    have hsq : Real.sqrt (A t * A s) ≤ Ā := by
      calc Real.sqrt (A t * A s) ≤ Real.sqrt (Ā * Ā) :=
            Real.sqrt_le_sqrt (mul_le_mul (hA t ht).2 (hA s ⟨hrs.le, le_rfl⟩).2
              (hA s ⟨hrs.le, le_rfl⟩).1 hĀ)
        _ = Ā := Real.sqrt_mul_self hĀ
    have hkey : Real.sqrt (t / s) * Real.sqrt (e t * e s) = t * Real.sqrt (f t * f s) := by
      have h1 : Real.sqrt (t / s) * Real.sqrt (e t * e s) = Real.sqrt ((t / s) * (e t * e s)) :=
        (Real.sqrt_mul (div_nonneg ht0.le hs.le) _).symm
      have h2 : (t / s) * (e t * e s) = t ^ 2 * (f t * f s) := by
        have e1 : f t = e t / t := rfl
        rw [e1, hfs]
        field_simp
      rw [h1, h2, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht0.le]
    rw [hkey] at h
    have hamgm : Real.sqrt (f t * f s) ≤ (f t + f s) / 2 := by
      refine Real.sqrt_le_iff.2 ⟨by linarith [hf0 t ht, hf0 s ⟨hrs.le, le_rfl⟩], ?_⟩
      nlinarith [sq_nonneg (f t - f s)]
    have h3 : ‖⟪U s, U' t⟫_ℂ‖ ≤ C * Ā * (Real.sqrt (f t * f s) + 1) := by
      have h4 : t * ‖⟪U s, U' t⟫_ℂ‖ ≤ C * Real.sqrt (A t * A s) * (t * (Real.sqrt (f t * f s) + 1)) := by
        exact h.trans (le_of_eq (by ring))
      have h5 : ‖⟪U s, U' t⟫_ℂ‖ ≤ C * Real.sqrt (A t * A s) * (Real.sqrt (f t * f s) + 1) := by
        have := h4
        rw [mul_left_comm] at this
        exact le_of_mul_le_mul_left this ht0
      exact h5.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hC)
        (by positivity))
    refine h3.trans ?_
    simp only [hg₂]
    exact mul_le_mul_of_nonneg_left (by linarith) hCĀ
  obtain ⟨hH1, hH2⟩ := norm_sub_sq_le_of_pairing hrs.le hU hg₁i hg₂i b1 b2
  -- evaluate the integrals
  have hI1 : ∫ t in r..s, g₁ t = C * Ā * ((∫ t in r..s, f t) + (s - r)) := by
    simp only [hg₁]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint
      intervalIntegrable_const]
    simp
  have hI2 : ∫ t in r..s, g₂ t = C * Ā * (((∫ t in r..s, f t) + (s - r) * f s) / 2 + (s - r)) := by
    simp only [hg₂]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      ((hint.add intervalIntegrable_const).mul_const (1 / 2 : ℝ)) intervalIntegrable_const,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_add hint intervalIntegrable_const]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hfs' : (s - r) * f s ≤ e s := by
    rw [hfs, mul_div_assoc']
    rw [div_le_iff₀ hs]
    nlinarith [mul_nonneg hr.le (he s ⟨hrs.le, le_rfl⟩)]
  have hes := he s ⟨hrs.le, le_rfl⟩
  have hsr : s - r ≤ s := by linarith
  rw [intervalIntegral.integral_add hg₁i hg₂i, hI1, hI2] at hH2
  rw [hI1] at hH1
  constructor
  · refine hH1.trans ?_
    nlinarith [mul_nonneg hCĀ hF0, mul_nonneg hCĀ hes, mul_nonneg hCĀ hs.le, mul_nonneg hCĀ (sub_nonneg.2 hsr)]
  · refine hH2.trans ?_
    nlinarith [mul_nonneg hCĀ hF0, mul_nonneg hCĀ hes, mul_nonneg hCĀ hs.le,
      mul_nonneg hCĀ (sub_nonneg.2 hsr), mul_nonneg hCĀ (sub_nonneg.2 hfs')]

end ThermalCrystals.Ground
