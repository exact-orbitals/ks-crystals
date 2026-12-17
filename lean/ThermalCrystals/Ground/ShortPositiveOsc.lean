import ThermalCrystals.Ground.ShortCancel
import ThermalCrystals.Ground.ShortOscSum

/-! The positive powers suppress receiver oscillation on the graph image. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter
open scoped Nat Topology
namespace ThermalCrystals.Ground.JOrigin
open AxisBootstrap

private theorem zero_osc {d : ℕ} {L : ℝ} :
    ReceiverDifference L (fun _ (_ : Chart d) => 0) := by
  refine ⟨fun _ => True,Eventually.of_forall (fun _ => trivial),?_⟩
  intro ε hε
  refine Eventually.of_forall fun z _ δ hδ => Eventually.of_forall fun _ => ⟨0,?_⟩
  refine Eventually.of_forall fun _ => ?_
  rw [sub_zero,norm_zero]
  exact add_nonneg (mul_nonneg hε.le (norm_nonneg _)) hδ.le

/-- All indices in the tail share one set of good chart points. The centre
may vary with both the index and the receiver sphere. -/
private theorem power_osc {d k : ℕ} {L C : ℝ} (w : ℝ) (hk : 2 ≤ k)
    (f : ℕ → Chart d → ℂ) (hC : 0 ≤ C)
    (variation : ∀ᶠ n in atTop, ∀ᵐ z ∂volume.restrict (ball (0 : Chart d) L),
      ∃ c : ℂ, ∀ᵐ (ω : sphere (0 : Phys) 1) ∂sphMeasure,
        ‖f n (z.1,‖z.2‖ • (ω : Phys)) - c‖ ≤ C * (‖z.2‖ ^ (1/2:ℝ) + ‖z.2‖)) :
    ReceiverDifference L (fun n z => ((w * ‖z.1‖ ^ k : ℝ) : ℂ) * f n z) := by
  let osc := fun z : Chart d => C * (‖z.2‖ ^ (1/2:ℝ) + ‖z.2‖)
  obtain ⟨N,hN⟩ := eventually_atTop.mp variation
  let good := fun z : Chart d => ∀ n ≥ N, ∃ c : ℂ,
    ∀ᵐ (ω : sphere (0 : Phys) 1) ∂sphMeasure, ‖f n (z.1,‖z.2‖ • (ω : Phys)) - c‖ ≤ osc z
  refine ⟨good,?_,?_⟩
  · unfold good
    refine ae_all_iff.mpr fun n => ?_
    by_cases hn : N ≤ n
    · exact (hN n hn).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hn h).elim
  have small : Tendsto (fun z : Chart d => ‖w‖ * osc z) (𝓝 0) (𝓝 0) := by
    have hs : Continuous (fun z : Chart d => ‖z.2‖ ^ (1/2:ℝ)) :=
      continuous_snd.norm.rpow_const fun _ => Or.inr (by norm_num)
    have ct : Continuous (fun z : Chart d => ‖w‖ * osc z) :=
      continuous_const.mul (continuous_const.mul (hs.add continuous_snd.norm))
    simpa [osc,Real.zero_rpow (show (1/2:ℝ) ≠ 0 by norm_num)] using ct.tendsto 0
  intro ε hε
  filter_upwards [small.eventually (ge_mem_nhds hε),ball_mem_nhds (0 : Chart d) one_pos]
    with z hz hu
  intro ok δ hδ
  have scale : ‖w‖ * osc z ≤ ε := hz
  let c : ℂ := ((w * ‖z.1‖ ^ k : ℝ) : ℂ)
  have hc : ‖c‖ ≤ ‖w‖ * ‖radius z ^ (2:ℝ)‖ := by
    have h₁ := (norm_fst_le z).trans (mem_ball_zero_iff.mp hu).le
    dsimp only [c]
    rw [Complex.norm_real,norm_mul,norm_pow,norm_norm,Real.rpow_two,
      Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one (norm_nonneg _) h₁ hk).trans
      (pow_le_pow_left₀ (norm_nonneg _) (theoremJ_fst_le_radius z) 2)) (norm_nonneg _)
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨a,ha⟩ := ok n hn
  refine ⟨c * a,?_⟩
  filter_upwards [ha] with ω he
  change ‖c * f n (z.1,‖z.2‖ • (ω : Phys)) - c * a‖ ≤ _
  rw [← mul_sub,norm_mul]
  refine (mul_le_mul_of_nonneg_left he (norm_nonneg c)).trans ?_
  have nn : 0 ≤ osc z := by unfold osc; positivity
  refine (mul_le_mul_of_nonneg_right hc nn).trans ?_
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right scale (norm_nonneg _)).trans (le_add_of_nonneg_right hδ.le)

/-- Each active angular coupling needs only a bound on its receiver variation. -/
theorem positive_osc {d : ℕ} {L : ℝ} (b : Fin (2*d+1)) (m : ℕ)
    (F : ℕ → Chart d → ModeValues)
    (conv : ∀ t, t ≤ m → ∀ (ι : Fin t → Fin 3) e, e ≤ t+d → d+2 ≤ t+e →
      ∀ i, theoremJ_coupling d b ι e i ≠ 0 → ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop,
        ∀ᵐ z ∂volume.restrict (ball (0 : Chart d) L), ∃ c : ℂ,
          ∀ᵐ (ω : sphere (0 : Phys) 1) ∂sphMeasure,
            ‖F n (z.1,‖z.2‖ • (ω : Phys)) t ι e i - c‖ ≤ C * (‖z.2‖ ^ (1/2:ℝ) + ‖z.2‖)) :
    ReceiverDifference L (fun n z => positiveModes d b ‖z.1‖ m (F n z)) := by
  simp only [positiveModes,Finset.sum_range]
  refine receiver_sum _ ?_
  intro t
  refine receiver_sum _ ?_
  intro ι
  refine receiver_sum _ ?_
  intro e
  refine receiver_sum _ ?_
  intro i
  by_cases h : d+2 ≤ t.val+e.val
  · simp only [if_pos h]
    by_cases hc : theoremJ_coupling d b ι e.val i = 0
    · simp only [hc,mul_zero,zero_mul,Complex.ofReal_zero]
      exact zero_osc
    obtain ⟨C,hC,variation⟩ := conv t.val (Nat.lt_succ_iff.mp t.isLt) ι e.val
      (Nat.lt_succ_iff.mp e.isLt) h i hc
    exact power_osc (k := t.val+e.val-d) _ (by omega)
      (fun n z => F n z t.val ι e.val i) hC variation
  · simp only [if_neg h]
    exact zero_osc

end ThermalCrystals.Ground.JOrigin
