import ThermalCrystals.Ground.TwoHoleShellRatesLowerMode
import ThermalCrystals.Ground.TwoHoleShellRatesLowerModeExp
import ThermalCrystals.Ground.TwoHoleShellRatesDyadicAssembly

/-! # One Cartesian word on the full chart from ShellRates windows

The outer dyadic interval [log(R/2), log R] is inside the window at R/2.
Run the Cartesian assembly on these actual intervals. No log derivative
past log R and no extension across the outer sphere is needed.
-/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal

universe u

namespace ThermalCrystals.Ground
open DyadicAssembly ShellRates
open private ShellRates.terms_bound ShellRates.phys_rate from ThermalCrystals.Ground.TwoHoleShellRatesDyadicAssembly

private theorem g2_top_dyadic_window {H : Type*} [NormedAddCommGroup H]
    {R A γ : ℝ} (hR : 0 < R) (hA : 0 ≤ A) {v : ℝ → H}
    (hv : WinRate v (R/2) A γ) (m : ℕ) :
    AEStronglyMeasurable v (volume.restrict (dyadicLogInterval R m)) ∧
    ∫⁻ s in dyadicLogInterval R m, ‖v s‖ₑ^2 ≤
      ENNReal.ofReal (((2 : ℝ)^|γ| * A)^2 * (dyadicShellRadius R m)^(2*γ)) := by
  have ht := dyadicShellRadius_pos hR m
  have hle : dyadicShellRadius R m ≤ R := by
    unfold dyadicShellRadius
    exact mul_le_of_le_one_right hR.le (pow_le_one₀ (by norm_num) (by norm_num))
  obtain ⟨hm,hb⟩ := hv.half hA _ ht (by linarith only [hle])
  rw [dyadicLogInterval, dyadicShellRadius_succ, Real.log_div ht.ne' two_ne_zero]
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  rw [mul_pow, ShellRates.rpow_sq ht] at hb
  have h := ENNReal.ofReal_le_ofReal hb
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)] at h
  simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using h

/-- For a specified positive word the constant term contributes zero.
The constant is chosen before the Hilbert space and every input row.
The shell m=0 is included in the very same weak jet as the inner shells. -/
theorem g2_top_full_window_word (n p : ℕ) (hn : 0 < n) {R γ : ℝ} (hR : 0 < R)
    (he : 0 < (n : ℝ) - 2*p + 2*γ) (w : List (Fin n)) (hw : w.length = p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] (v : ℕ → ℝ → H) (A : ℝ), 0 ≤ A →
      (∀ j < p, HasLogShellDerivativeOn (Iio (Real.log R)) (v j) (v (j+1))) →
      (∀ j ≤ p, WinRate (v j) (R/2) A γ) →
      IsHilbertSobolevJetOn (ball (0 : Space n) R) p (jet v n) ∧
      (∫ x in ball (0 : Space n) R, ‖jet v n w x‖^2) ≤ C * A^2 := by
  obtain ⟨c,hc,ht⟩ := ShellRates.terms_bound.{u} (p := p) γ hR hw.le (terms n w)
  let S := (volume : Measure (Space n)).toSphere.real univ
  let b := (2 : ℝ)^|γ|
  let a := ((n : ℝ)+2*γ) - 2*(w.length : ℝ)
  let T := ∑' m, (dyadicShellRadius R m)^a
  have hS : 0 ≤ S := measureReal_nonneg
  have ha : 0 < a := by unfold a; rw [hw]; linarith only [he]
  have hT : 0 ≤ T := tsum_nonneg fun m => Real.rpow_nonneg (dyadicShellRadius_pos hR m).le _
  refine ⟨c * S * b^2 * T, by positivity, ?_⟩
  intro H _ _ _ v A hA hweak hrate
  have hwin := fun j hj => g2_top_dyadic_window hR hA (hrate j hj)
  have tw : EulerTower n p R γ v := by
    refine ⟨fun j hj => ?_, hweak⟩
    exact shellBound_of_unweighted_log_rate hn hR (fun m => (hwin j hj m).1)
      (sq_nonneg (b*A)) (fun m => (hwin j hj m).2)
  have base : ∀ j ≤ p, ∀ m, ∫⁻ x in dyadicShell n R m, ‖v j (Real.log ‖x‖)‖ₑ^2 ≤
      ENNReal.ofReal (S * (b*A)^2 * (dyadicShellRadius R m)^((n:ℝ)+2*γ)) :=
    fun j hj m => ShellRates.phys_rate hn hR (sq_nonneg (b*A)) (fun i => (hwin j hj i).1)
      (fun i => (hwin j hj i).2) m
  have hj := ht H v (S*(b*A)^2) (by positivity) tw base
  have hclosed : ∫⁻ x in closedBall (0 : Space n) R, ‖jet v n w x‖ₑ^2 ≤
      ENNReal.ofReal (c * (S*(b*A)^2) * T) := by
    have h := dyadic_lintegral_bound hn hR ha (by positivity : 0 ≤ c*(S*(b*A)^2))
      (fun x => ‖jet v n w x‖ₑ^2) hj
    rwa [tsum_mul_left] at h
  have hjet := (radial_sobolev_jet tw hn hR he).1
  refine ⟨hjet, ?_⟩
  have hi := ((hjet.memLp w hw.le).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0))
  have hb : ∫⁻ x in ball (0 : Space n) R, ‖jet v n w x‖ₑ^2 ≤
      ENNReal.ofReal (c * S * b^2 * T * A^2) := by
    rw [show c * S * b^2 * T * A^2 = c * (S*(b*A)^2) * T by ring]
    exact (lintegral_mono_set ball_subset_closedBall).trans hclosed
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ c * S * b^2 * T * A^2)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
  simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using hb

end ThermalCrystals.Ground
