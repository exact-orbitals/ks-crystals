import ThermalCrystals.Ground.TheoremJRowSplitLimits

/-! Two multipliers for the centred gain of a finite angular band. -/
noncomputable section
set_option autoImplicit false
open Metric Filter
open scoped Topology
namespace ThermalCrystals.Ground
open AxisBootstrap

variable {d : ℕ}

/-- Multiplication by a receiver coefficient Lipschitz at zero. -/
theorem CentredGain.pair {f : Chart d → ℂ} (hf : CentredGain f) (g : Phys → ℂ)
    {C : ℝ} (nn : 0 ≤ C) (step : ∀ y, ‖g y - g 0‖ ≤ C * ‖y‖) :
    CentredGain (fun z => g z.2 * f z) := by
  refine hf.mul_const_of_bound (m := fun z => g z.2) (M := C + ‖g 0‖) ?_ ?_
  · filter_upwards [ball_mem_nhds (0 : Chart d) zero_lt_one] with z hz
    exact (norm_le_norm_sub_add (g z.2) (g 0)).trans (add_le_add_left
      ((step _).trans (mul_le_of_le_one_right nn
        ((norm_snd_le z).trans (mem_ball_zero_iff.mp hz).le))) _)
  · filter_upwards [ball_mem_nhds (0 : Chart d) zero_lt_one] with z hz
    have hy := (norm_snd_le z).trans (mem_ball_zero_iff.mp hz).le
    refine (step z.2).trans (mul_le_mul (le_add_of_nonneg_right (norm_nonneg _)) ?_
      (norm_nonneg _) (by positivity))
    rw [← Real.sqrt_eq_rpow]
    exact (Real.le_sqrt (norm_nonneg _) (norm_nonneg _)).mpr (by nlinarith [norm_nonneg z.2])

theorem CentredGain.power {f : Chart d → ℂ} (hf : CentredGain f) (m : ℕ) :
    CentredGain (fun z => ((‖z.1‖^m : ℝ) : ℂ) * f z) := by
  refine hf.mul_const_of_bound (m := fun z => ((‖z.1‖^m : ℝ) : ℂ)) (M := 1) ?_ ?_
  · filter_upwards [ball_mem_nhds (0 : Chart d) zero_lt_one] with z hz
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_one₀ (norm_nonneg _) ((norm_fst_le z).trans (mem_ball_zero_iff.mp hz).le)
  · exact Eventually.of_forall fun z => by rw [sub_self,norm_zero]; positivity

end ThermalCrystals.Ground
