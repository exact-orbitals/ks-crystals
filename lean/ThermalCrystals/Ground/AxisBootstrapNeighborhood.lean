import ThermalCrystals.Ground.AxisBootstrapTaylor
import Mathlib.Analysis.Asymptotics.Lemmas

/-! # Passage from dyadic test balls to the full joint Euclidean neighborhood -/

noncomputable section
open MeasureTheory Metric Set Filter Function
open scoped Topology ContDiff Asymptotics
namespace ThermalCrystals.Ground.AxisBootstrap

theorem norm_le_radius {d : ℕ} (w : Chart d) : ‖w‖≤radius w := by
  change max ‖w.1‖ ‖w.2‖≤Real.sqrt (‖w.1‖^2+‖w.2‖^2)
  apply max_le <;> apply Real.le_sqrt_of_sq_le <;> nlinarith [sq_nonneg ‖w.1‖,sq_nonneg ‖w.2‖]

theorem littleO_of_dyadic_balls {d : ℕ} {E : Type*} [NormedAddCommGroup E] {F : Chart d → E}
    {β : ℝ} (hβ : 0<β)
    (h : ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop, ∀ w : Chart d, ‖w‖<dyadic n → ‖F w‖≤ε*dyadic n^β) :
    F =o[𝓝 0] (fun w => radius w^β) := by
  have hd : Tendsto (fun n => dyadic n^β) atTop (𝓝 0) := by
    simp only [dyadic_power]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_lt_one (by norm_num) (by norm_num) hβ)
  have hz : ‖F 0‖≤0 := by
    apply ge_of_tendsto hd
    filter_upwards [h 1 zero_lt_one] with n hn
    simpa only [one_mul] using hn 0 (by simpa using dyadic_pos n)
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  let δ := ε/(4:ℝ)^β
  have hδ : 0<δ := div_pos hε (Real.rpow_pos_of_pos (by norm_num) _)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h δ hδ)
  let s := min (1/4:ℝ) (dyadic N/4)
  have hs : 0<s := lt_min (by norm_num) (div_pos (dyadic_pos N) (by norm_num))
  filter_upwards [ball_mem_nhds (0 : Chart d) hs] with w hw
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (radius_nonneg w) β)]
  by_cases h0 : w=0
  · subst w
    exact hz.trans (mul_nonneg hε.le (Real.rpow_nonneg (radius_nonneg _) _))
  have hp := norm_pos_iff.mpr h0
  have hw₀ := (mem_ball_zero_iff.mp hw).trans_le (min_le_left _ _)
  have hwN := (mem_ball_zero_iff.mp hw).trans_le (min_le_right _ _)
  obtain ⟨n,hn,hlo⟩ := exists_nat_pow_near_of_lt_one (show 0<2*‖w‖ by positivity)
    (show 2*‖w‖≤1 by linarith) (show (0:ℝ)<1/2 by norm_num) (by norm_num)
  change dyadic (n+1)<2*‖w‖ at hn
  change 2*‖w‖≤dyadic n at hlo
  have hnN : N≤n := by
    by_contra! hsmall
    have ha := antitone_nat_of_succ_le dyadic_succ_le (show n+1≤N by omega)
    linarith
  have hupper : dyadic n≤4*radius w := by
    rw [dyadic_succ] at hn
    linarith [norm_le_radius w]
  calc ‖F w‖ ≤ δ*dyadic n^β := hN n hnN w (by linarith)
       _ ≤ δ*(4*radius w)^β := mul_le_mul_of_nonneg_left
         (Real.rpow_le_rpow (dyadic_pos n).le hupper hβ.le) hδ.le
       _ = _ := by
         rw [Real.mul_rpow (by norm_num) (radius_nonneg w),← mul_assoc]
         dsimp only [δ]
         rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<4) β).ne']

end ThermalCrystals.Ground.AxisBootstrap
