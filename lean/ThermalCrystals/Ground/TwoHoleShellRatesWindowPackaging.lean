import ThermalCrystals.Ground.TwoHoleLeafStatements
import ThermalCrystals.Ground.TwoHoleShellRatesLogWindow
import ThermalCrystals.Ground.TwoHoleShellRatesWindowRate
import ThermalCrystals.Ground.TwoHoleShellRatesExpTower
import ThermalCrystals.Ground.TwoHoleShellRatesInterpolation
import ThermalCrystals.Ground.TwoHoleShellRatesBaseRate

/-! # Shell rates, final assembly, part A: the rate of a constant and the packaging of shell rates as
window rates. -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff ENNReal Topology

universe u

namespace ThermalCrystals.Ground.ShellRates

/-- A constant has rate `-ε` on windows up to `T`. -/
theorem const_rate {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (c : H) {T ε : ℝ}
    (hT : 0 < T) (hε : 0 ≤ ε) :
    WinRate (fun _ => c) T (Real.sqrt (2 * Real.log 2) * T ^ ε * ‖c‖) (-ε) := by
  intro t ht htT
  have hl := Real.log_pos one_lt_two
  have : IsFiniteMeasure (volume.restrict (win t)) :=
    isFiniteMeasure_restrict.2 (by unfold win; exact measure_Icc_lt_top.ne)
  refine ⟨memLp_const c, ?_⟩
  rw [setIntegral_const, smul_eq_mul]
  unfold win
  rw [Real.volume_real_Icc_of_le (by linarith)]
  have h1 : 1 ≤ T ^ ε * t ^ (-ε) := by
    rw [Real.rpow_neg ht.le, ← div_eq_mul_inv, ← Real.div_rpow hT.le ht.le]
    exact Real.one_le_rpow ((one_le_div ht).2 htT) hε
  have e : (Real.sqrt (2 * Real.log 2) * T ^ ε * ‖c‖ * t ^ (-ε)) ^ 2 =
      (2 * Real.log 2) * ‖c‖ ^ 2 * (T ^ ε * t ^ (-ε)) ^ 2 := by
    rw [show Real.sqrt (2 * Real.log 2) * T ^ ε * ‖c‖ * t ^ (-ε) =
      Real.sqrt (2 * Real.log 2) * (‖c‖ * (T ^ ε * t ^ (-ε))) by ring, mul_pow,
      Real.sq_sqrt (by positivity)]
    ring
  rw [e]
  have h2 : 1 ≤ (T ^ ε * t ^ (-ε)) ^ 2 := one_le_pow₀ h1
  have : 0 ≤ 2 * Real.log 2 * ‖c‖ ^ 2 := by positivity
  calc (Real.log t + Real.log 2 - (Real.log t - Real.log 2)) * ‖c‖ ^ 2
      = 2 * Real.log 2 * ‖c‖ ^ 2 * 1 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 this

/-- Shell bounds in dimension `n` give a window rate. -/
theorem shell_rate (n : ℕ) (hn : 0 < n) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [NormedSpace ℝ H] (U : ℝ → H) (T B α : ℝ), 0 ≤ B →
      (∀ t : ℝ, 0 < t → t ≤ T →
        MemLp (fun x : EuclideanSpace ℝ (Fin n) => U (Real.log ‖x‖)) 2
          (volume.restrict {x | t / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * t}) ∧
        t ^ (-(n : ℝ)) * ∫ x in {x : EuclideanSpace ℝ (Fin n) | t / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * t},
            ‖U (Real.log ‖x‖)‖ ^ 2 ≤ (B * t ^ α) ^ 2) →
      WinRate U T (Real.sqrt C * B) α := by
  obtain ⟨C, hC, h⟩ := shell_to_log.{u} n hn
  refine ⟨C, hC, fun H _ _ U T B α hB hU t ht htT => ?_⟩
  obtain ⟨m, b⟩ := h H U t ht (hU t ht htT).1
  refine ⟨m, b.trans ?_⟩
  calc C * (t ^ (-(n : ℝ)) * ∫ x in {x : EuclideanSpace ℝ (Fin n) | t / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * t},
            ‖U (Real.log ‖x‖)‖ ^ 2) ≤ C * (B * t ^ α) ^ 2 :=
        mul_le_mul_of_nonneg_left (hU t ht htT).2 hC
    _ = (Real.sqrt C * B * t ^ α) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hC]; ring

lemma rpow_sq {t : ℝ} (ht : 0 < t) (a : ℝ) : (t ^ a) ^ 2 = t ^ (2 * a) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
  congr 1
  push_cast
  ring

end ThermalCrystals.Ground.ShellRates
