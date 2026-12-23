module

public import ThermalCrystals.Ground.AngularWeight

/-! # Same-regularization transfers between neighboring angular degrees -/

@[expose] public noncomputable section
namespace ThermalCrystals.Ground.ColumnRegularity

private theorem angularWeight_sqrt {δ r : ℝ} (a : ℝ) (h : 0 ≤ r^2+δ^2) :
    angularWeight a δ r = (Real.sqrt (r^2+δ^2))^(-a) := by
  rw [Real.sqrt_eq_rpow,←Real.rpow_mul h]
  unfold angularWeight
  congr 1
  ring

/-- A Taylor term of order `k-d` incurs the lower angular weight with exactly the
same regularization parameter. This bound remains valid at the origin. -/
theorem angularWeight_taylor_regularized {d k : ℕ} (hdk : d ≤ k) (ε : ℝ) {δ r : ℝ}
    (hδ : 0 < δ) (hr : 0 ≤ r) : angularWeight (angularExponent k ε) δ r * r^(k-d) ≤
        angularWeight (angularExponent d ε) δ r := by
  let s := Real.sqrt (r^2+δ^2)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hrs : r ≤ s := (Real.le_sqrt hr (by positivity)).mpr (by nlinarith [sq_nonneg δ])
  have hB : 0 ≤ r^2+δ^2 := by positivity
  rw [angularWeight_sqrt _ hB,angularWeight_sqrt _ hB]
  change s^(-angularExponent k ε)*r^(k-d) ≤ s^(-angularExponent d ε)
  calc _ ≤ s^(-angularExponent k ε)*s^(k-d) :=
         mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrs _) (Real.rpow_nonneg hs.le _)
       _ = _ := by rw [←Real.rpow_natCast,←Real.rpow_add hs,Nat.cast_sub hdk]; congr 1; unfold angularExponent; ring

/-- One factor of inverse radius controls the next field-mask localization term. -/
theorem angularWeight_predecessor (k : ℕ) (ε : ℝ) {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) :
    (angularWeight (angularExponent (k+1) ε) δ r)^2 ≤
      (angularWeight (angularExponent k ε) δ r)^2/r^2 := by
  have h := angularWeight_taylor_regularized (d := k) (k := k+1) (by omega) ε hδ hr.le
  simp only [Nat.add_sub_cancel_left,pow_one] at h
  apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
  rw [←mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (angularWeight_pos _ hδ _).le hr.le) h _

/-- The first weighted degree is bounded by the inverse-radius term and the mass of the
unweighted base. -/
theorem angularWeight_base {ε δ r : ℝ} (hε : 0 < ε) (he : ε < 1/4) (hδ : 0 < δ) (hr : 0 < r) :
    (angularWeight (angularExponent 0 ε) δ r)^2 ≤ 1+1/r^2 := by
  let a := angularExponent 0 ε
  have ha : 0 ≤ a := by dsimp [a,angularExponent]; linarith
  have ha1 : a ≤ 1 := by dsimp [a,angularExponent]; linarith
  have h := angularWeight_le_of_le a ha δ hr le_rfl
  by_cases hr1 : 1 ≤ r
  · have h' : r^(-a) ≤ 1 := by simpa using Real.rpow_le_rpow_of_exponent_le hr1 (show -a ≤ 0 by linarith)
    have := pow_le_pow_left₀ (angularWeight_pos a hδ r).le (h.trans h') 2
    change (angularWeight a δ r)^2 ≤ _
    calc (angularWeight a δ r)^2 ≤ 1 := by simpa only [one_pow] using this
         _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have h' : r^(-a) ≤ r^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_ge hr (le_of_not_ge hr1) (by linarith)
    rw [Real.rpow_neg_one] at h'
    have h'' := pow_le_pow_left₀ (angularWeight_pos a hδ r).le (h.trans h') 2
    rw [inv_pow] at h''
    simpa only [one_div] using h''.trans (le_add_of_nonneg_left zero_le_one)

end ThermalCrystals.Ground.ColumnRegularity
