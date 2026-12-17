import ThermalCrystals.Ground.AxisBootstrapSmallErrors
import ThermalCrystals.Ground.AxisBootstrapGeometric

/-! # Fixed lower Taylor coefficients on the nested physical chart balls -/

noncomputable section
open MeasureTheory Metric Set Filter Function
open scoped Topology ContDiff
namespace ThermalCrystals.Ground.AxisBootstrap

def dyadic (n : ℕ) : ℝ := (1/2:ℝ)^n

theorem dyadic_pos (n : ℕ) : 0<dyadic n := by dsimp [dyadic]; positivity
theorem dyadic_succ (n : ℕ) : dyadic (n+1)=dyadic n/2 := by simp [dyadic,pow_succ,div_eq_mul_inv]
theorem dyadic_succ_le (n : ℕ) : dyadic (n+1)≤dyadic n := by rw [dyadic_succ]; linarith [dyadic_pos n]
theorem dyadic_tendsto : Tendsto dyadic atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),.of_forall dyadic_pos⟩

theorem dyadic_power (n : ℕ) (s : ℝ) : dyadic n ^ s = ((1/2:ℝ)^s)^n := by
  rw [dyadic,← Real.rpow_natCast_mul (by norm_num),mul_comm,Real.rpow_mul_natCast (by norm_num)]

/-- Each entry measures the complete multilinear derivative on the current ball. -/
def SmallJetDifference {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : ℕ → Chart d → E) (β : ℝ) (k : ℕ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop, ∀ w : Chart d, ‖w‖≤dyadic n →
    dyadic n ^ k * ‖iteratedFDeriv ℝ k (V n) w - iteratedFDeriv ℝ k (V (n+1)) w‖ ≤ ε*dyadic n^β

theorem WeakPoissonOn.dyadic_errors {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {L β : ℝ} (hL : 0<L)
    {u f : Chart d → E} (hpde : WeakPoissonOn (ball 0 L) u f) (hu : IntegrableOn u (ball 0 L))
    (hf : IntegrableOn f (ball 0 L)) (hcont : ContinuousOn u (ball 0 L)) (hsource : VanishingBudget f β) :
    (∀ k, SmallJetDifference (fun n => average (ball 0 L) (kernel d) (dyadic n)⁻¹ u) β k) ∧
    ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop, ∀ w : Chart d, ‖w‖≤dyadic n →
      ‖average (ball 0 L) (kernel d) (dyadic n)⁻¹ u w-u w‖ ≤ ε*dyadic n^β := by
  constructor
  · intro k ε hε
    filter_upwards [dyadic_tendsto.eventually (hpde.small_errors hL hu hf hcont hsource k hε)]
      with n hn w hw
    simpa only [jet,dyadic_succ] using (hn w hw).1
  · intro ε hε
    filter_upwards [dyadic_tendsto.eventually (hpde.small_errors hL hu hf hcont hsource 0 hε)]
      with n hn w hw using (hn w hw).2

theorem dyadic_weight_cancel (n k : ℕ) (β : ℝ) : dyadic n ^ (β-k) * dyadic n ^ k = dyadic n ^ β := by
  rw [← Real.rpow_natCast,← Real.rpow_add (dyadic_pos n),sub_add_cancel]

theorem SmallJetDifference.lower_limit {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {V : ℕ → Chart d → E} {β : ℝ} {k : ℕ} (h : SmallJetDifference V β k) (hk : (k:ℝ)<β) :
    ∃ v : (Chart d [×k]→L[ℝ] E), Tendsto (fun n => iteratedFDeriv ℝ k (V n) 0) atTop (𝓝 v) ∧
      ∀ ε : ℝ, 0<ε → ∀ᶠ n in atTop,
        dyadic n^k*‖iteratedFDeriv ℝ k (V n) 0-v‖ ≤ ε*dyadic n^β := by
  let r := (1/2:ℝ)^(β-k)
  let x (n : ℕ) := iteratedFDeriv ℝ k (V n) 0
  have hr : 0<r := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : r<1 := Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hk)
  have hs (ε : ℝ) (hε : 0<ε) : ∀ᶠ n in atTop, dist (x n) (x (n+1)) ≤ ε*r^n := by
    filter_upwards [h ε hε] with n hn
    have H := hn 0 (by simpa only [norm_zero] using (dyadic_pos n).le)
    rw [dist_eq_norm]
    apply (mul_le_mul_iff_right₀ (pow_pos (dyadic_pos n) k)).mp
    dsimp only [x,r]
    rw [← dyadic_power]
    apply H.trans_eq
    rw [← dyadic_weight_cancel n k β]
    ring
  obtain ⟨v,hv,herr⟩ := geometric_jet_limit x hr hr1 hs
  refine ⟨v,hv,fun ε hε => ?_⟩
  filter_upwards [herr ε hε] with n hn
  rw [dist_eq_norm] at hn
  apply (mul_le_mul_of_nonneg_left hn (pow_nonneg (dyadic_pos n).le k)).trans_eq
  dsimp only [r]
  rw [← dyadic_power,← dyadic_weight_cancel n k β]
  ring

end ThermalCrystals.Ground.AxisBootstrap
