import ThermalCrystals.Ground.AxisBootstrapDyadic

/-! # The high Taylor derivative is small uniformly on nested chart balls -/

noncomputable section
open MeasureTheory Metric Set Filter Function
open scoped Topology ContDiff
namespace ThermalCrystals.Ground.AxisBootstrap

private def ballMax {d : ℕ} (A : Chart d → ℝ) (r : ℝ) := sSup (A '' closedBall 0 r)

private theorem ballMax_lower {d : ℕ} {A : Chart d → ℝ} (h : Continuous A)
    {r : ℝ} {w : Chart d} (hw : ‖w‖≤r) : A w≤ballMax A r := by
  exact le_csSup ((isCompact_closedBall (0:Chart d) r).image h).bddAbove
    ⟨w,mem_closedBall_zero_iff.mpr hw,rfl⟩

private theorem ballMax_upper {d : ℕ} (A : Chart d → ℝ) {r b : ℝ} (hr : 0≤r)
    (h : ∀ w, ‖w‖≤r → A w≤b) : ballMax A r≤b := by
  apply csSup_le
  · exact ⟨A 0,0,by simpa using hr,rfl⟩
  · rintro _ ⟨w,hw,rfl⟩
    exact h w (mem_closedBall_zero_iff.mp hw)

private theorem dyadic_factor (n k : ℕ) (β : ℝ) : dyadic n^((k:ℝ)-β)*dyadic n^β=dyadic n^k := by
  rw [← Real.rpow_add (dyadic_pos n),sub_add_cancel,Real.rpow_natCast]

theorem SmallJetDifference.upper_limit {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : ℕ → Chart d → E} (hV : ∀ n, ContDiff ℝ ∞ (V n)) {β : ℝ} {k : ℕ}
    (h : SmallJetDifference V β k) (hk : β<(k:ℝ)) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop, ∀ w : Chart d, ‖w‖≤dyadic n →
      dyadic n^k * ‖iteratedFDeriv ℝ k (V n) w‖ ≤ ε*dyadic n^β := by
  let J n := iteratedFDeriv ℝ k (V n)
  let c (n : ℕ) := dyadic n^((k:ℝ)-β)
  let r := (1/2:ℝ)^((k:ℝ)-β)
  let M n := ballMax (fun w => c n*‖J n w‖) (dyadic n)
  let e n := ballMax (fun w => c n*‖J n w-J (n+1) w‖) (dyadic n)
  have hJ (n : ℕ) : Continuous (J n) := (hV n).continuous_iteratedFDeriv (by simp)
  have hc (n : ℕ) : 0≤c n := Real.rpow_nonneg (dyadic_pos n).le _
  have hr : 0≤r := Real.rpow_nonneg (by norm_num) _
  have hr1 : r<1 := Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hk)
  have cs (n : ℕ) : c (n+1)=r*c n := by
    simp only [c,dyadic_power,pow_succ,r]; ring
  have hm (n : ℕ) {w : Chart d} (hw : ‖w‖≤dyadic n) : c n*‖J n w‖≤M n :=
    ballMax_lower (continuous_const.mul (hJ n).norm) hw
  have he (n : ℕ) {w : Chart d} (hw : ‖w‖≤dyadic n) : c n*‖J n w-J (n+1) w‖≤e n :=
    ballMax_lower (continuous_const.mul ((hJ n).sub (hJ _)).norm) hw
  have hM0 n : 0≤M n := (mul_nonneg (hc n) (norm_nonneg _)).trans
    (hm n (w := 0) (by simpa only [norm_zero] using (dyadic_pos n).le))
  have he0 n : 0≤e n := (mul_nonneg (hc n) (norm_nonneg _)).trans
    (he n (w := 0) (by simpa only [norm_zero] using (dyadic_pos n).le))
  have e0 : Tendsto e atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [h (ε/2) (by positivity)] with n hn
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (he0 _)]
    apply lt_of_le_of_lt (ballMax_upper _ (dyadic_pos n).le ?_) (by linarith : ε/2<ε)
    intro w hw
    apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos (dyadic_pos n) β)).mp
    calc (c n*‖J n w-J (n+1) w‖)*dyadic n^β = dyadic n^k*‖J n w-J (n+1) w‖ := by
           rw [mul_right_comm,dyadic_factor]
         _ ≤ _ := hn w hw
  have step (n : ℕ) : M (n+1) ≤ r*M n + r*e n := by
    apply ballMax_upper _ (dyadic_pos _).le
    intro w hw
    have hw' := hw.trans (dyadic_succ_le n)
    have tri : ‖J (n+1) w‖≤‖J n w‖+‖J n w-J (n+1) w‖ := by
      rw [norm_sub_rev]; linarith [norm_le_norm_sub_add (J (n+1) w) (J n w)]
    rw [cs,mul_assoc,← mul_add]
    apply mul_le_mul_of_nonneg_left _ hr
    calc c n*‖J (n+1) w‖ ≤ c n*(‖J n w‖+‖J n w-J (n+1) w‖) := mul_le_mul_of_nonneg_left tri (hc n)
         _ ≤ _ := by rw [mul_add]; exact add_le_add (hm n hw') (he n hw')
  have lim := geometric_contraction (A := M) (e := fun n => r*e n) hr hr1 hM0
    (by simpa only [mul_zero] using e0.const_mul r) (.of_forall step)
  intro ε hε
  filter_upwards [lim.eventually_lt_const hε] with n hn w hw
  have H := (hm n hw).trans hn.le
  calc dyadic n^k*‖J n w‖ = (c n*‖J n w‖)*dyadic n^β := by rw [mul_right_comm,dyadic_factor]
       _ ≤ _ := mul_le_mul_of_nonneg_right H (Real.rpow_nonneg (dyadic_pos n).le _)

end ThermalCrystals.Ground.AxisBootstrap
