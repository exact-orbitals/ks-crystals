import ThermalCrystals.Ground.ShortForm

/-! The two-centre scalar gauge in the frozen form pairing. -/
noncomputable section
set_option autoImplicit false
open Metric Filter Asymptotics
open scoped Topology
namespace ThermalCrystals.Ground.JOrigin
open AxisBootstrap

def formGauge {d : ℕ} (κ ζ : ℝ) (z : Chart d) : ℂ :=
  (Real.exp (-κ * ‖z.1‖ - ζ * ‖z.2‖) : ℂ)

/-- The first exponential stays bounded while the receiver exponential
differs from one by at most a constant times the receiver radius. -/
theorem formGauge_modulus {d : ℕ} (κ ζ : ℝ) :
    (fun z : Chart d => formGauge κ ζ z - formGauge κ ζ (z.1,0)) =O[𝓝 0]
      fun z => ‖z.2‖ ^ (1/2:ℝ) := by
  refine IsBigO.of_bound (Real.exp 1 * (2 * |ζ|)) ?_
  have small : Tendsto (fun z : Chart d => |-(ζ * ‖z.2‖)|) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_snd.tendsto (0 : Chart d)).norm.const_mul ζ).neg.abs
  filter_upwards [theoremJ_small_kappa_r (d := d) (-κ),small.eventually (ge_mem_nhds one_pos),
    ball_mem_nhds (0 : Chart d) one_pos] with z hx hy hz
  have h₁ := Real.exp_le_exp.mpr ((le_abs_self _).trans hx)
  have h₂ := Real.abs_exp_sub_one_le hy
  rw [abs_neg,abs_mul,abs_norm] at h₂
  have hs : ‖z.2‖ ≤ ‖z.2‖ ^ (1/2:ℝ) := Real.self_le_rpow_of_le_one (norm_nonneg _)
    ((norm_snd_le z).trans (mem_ball_zero_iff.mp hz).le) (by norm_num)
  simp only [formGauge,norm_zero,mul_zero,sub_zero,← Complex.ofReal_sub,Complex.norm_real]
  rw [Real.norm_eq_abs,sub_eq_add_neg (-κ * ‖z.1‖),Real.exp_add,← mul_sub_one,
    abs_mul,abs_of_pos (Real.exp_pos _),Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  refine (mul_le_mul h₁ h₂ (abs_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hs (abs_nonneg _)) (by norm_num)) (Real.exp_pos _).le

end ThermalCrystals.Ground.JOrigin
