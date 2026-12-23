module

public import ThermalCrystals.Ground.AxisRescalingHarmonicReproduction
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Large-radius harmonic estimates on the product chart. -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology ContDiff
namespace ThermalCrystals.Ground.AxisBootstrap

/-- A continuous function on the entire chart is integrable on any bounded
chart ball. The chart's volume is finite on each compact set. -/
private theorem chart_integrableOn_ball {d : ℕ} {H : Chart d → ℂ} (hH : Continuous H)
    (R : ℝ) : IntegrableOn H (ball 0 R) :=
  (hH.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall

/-- From the normalized weak equations on every chart ball, reproduction
gives global smoothness with no loss on either coordinate axis. -/
theorem contDiff_of_global_zero_source {d : ℕ} {H : Chart d → ℂ} (hH : Continuous H)
    (h : ∀ R : ℝ, WeakPoissonOn (ball 0 R) H 0) : ContDiff ℝ ∞ H := by
  rw [contDiff_iff_contDiffAt]
  intro w
  let R := ‖w‖ + 1
  have hw : w ∈ ball 0 R := mem_ball_zero_iff.mpr (lt_add_one _)
  exact ((h R).contDiffOn_zero_source isOpen_ball (chart_integrableOn_ball hH R)
    hH.continuousOn w hw).contDiffAt (isOpen_ball.mem_nhds hw)

/-- A globally weak harmonic profile of order-b growth has no derivative
of integer order larger than b, anywhere on the product chart. -/
theorem iteratedFDeriv_eq_zero_of_global_growth {d : ℕ} {H : Chart d → ℂ}
    (hH : Continuous H) (h : ∀ R : ℝ, WeakPoissonOn (ball 0 R) H 0)
    {M b : ℝ} (hM : 0 ≤ M) (hb : 0 ≤ b)
    (hg : ∀ z : Chart d, ‖H z‖ ≤ M*(1+‖z‖)^b)
    {k : ℕ} (hk : b < (k:ℝ)) (w : Chart d) :
    iteratedFDeriv ℝ k H w = 0 := by
  let C := jetBound (kernel d) k*M*3^b*volumeConstant d*2^(dimension d)
  have bound (A : ℝ) (hA : 1+‖w‖ ≤ A) :
      ‖iteratedFDeriv ℝ k H w‖ ≤ C*A^(b-(k:ℝ)) := by
    have hA0 : 0 < A := (by positivity : (0:ℝ)<1+‖w‖).trans_le hA
    let R := ‖w‖+3*A+1
    have hB : ball w (3*A) ⊆ ball 0 R := by
      intro z hz
      rw [mem_ball_zero_iff]
      have hz' : ‖z-w‖<3*A := by simpa only [mem_ball, dist_eq_norm] using hz
      have htri : ‖z‖ ≤ ‖z-w‖+‖w‖ := by
        simpa only [sub_add_cancel] using (norm_add_le (z-w) w)
      dsimp [R]
      linarith
    have hder := (h R).zero_source_iteratedFDeriv_bound isOpen_ball
      (chart_integrableOn_ball hH R) hH.continuousOn hA0 hB k
    have hmass : (∫ z in ball w (2*A), ‖H z‖) ≤
        (M*(3*A)^b)*(volumeConstant d*(2*A)^(dimension d)) := by
      have HInt : IntegrableOn H (ball w (2*A)) :=
        (chart_integrableOn_ball hH R).mono_set
          ((ball_subset_ball (by linarith : 2*A≤3*A)).trans hB)
      have hm : (∫ z in ball w (2*A), ‖H z‖) ≤ ∫ _ in ball w (2*A), M*(3*A)^b := by
        apply integral_mono_ae HInt.norm (integrableOn_const measure_ball_lt_top.ne)
        filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
        have hz' : ‖z-w‖<2*A := by simpa only [mem_ball, dist_eq_norm] using hz
        have htri : ‖z‖ ≤ ‖z-w‖+‖w‖ := by
          simpa only [sub_add_cancel] using (norm_add_le (z-w) w)
        exact (hg z).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) (by linarith) hb) hM)
      rw [setIntegral_const, chart_volume w (by positivity), smul_eq_mul] at hm
      exact hm.trans_eq (mul_comm _ _)
    refine hder.trans ((mul_le_mul_of_nonneg_left hmass
      (mul_nonneg (pow_nonneg (inv_nonneg.mpr hA0.le) _) (jetBound_nonneg _ _))).trans_eq ?_)
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤3) hA0.le, mul_pow]
    simp only [← Real.rpow_natCast, Nat.cast_add]
    rw [Real.inv_rpow hA0.le, ← Real.rpow_neg hA0.le]
    have he : A^(-(dimension d:ℝ)-(k:ℝ))*A^b*A^(dimension d:ℝ) = A^(b-(k:ℝ)) := by
      rw [← Real.rpow_add hA0, ← Real.rpow_add hA0]
      congr 1
      ring
    rw [neg_add_rev, add_comm (-(k:ℝ)) (-(dimension d:ℝ)), ← sub_eq_add_neg]
    calc
      _ = C*(A^(-(dimension d:ℝ)-(k:ℝ))*A^b*A^(dimension d:ℝ)) := by
        dsimp only [C]
        rw [Real.rpow_natCast]
        ring
      _ = _ := by rw [he]
  have hl : Tendsto (fun A : ℝ => C*A^(b-(k:ℝ))) atTop (𝓝 0) := by
    rw [show b-(k:ℝ) = -((k:ℝ)-b) by ring]
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (sub_pos.mpr hk)).const_mul C
  have hle : ‖iteratedFDeriv ℝ k H w‖ ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hl
      ((eventually_ge_atTop (1+‖w‖)).mono fun A hA => bound A hA)
  exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))

end ThermalCrystals.Ground.AxisBootstrap
