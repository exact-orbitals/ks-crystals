module

public import ThermalCrystals.Ground.LocalTwistGeometry
public import ThermalCrystals.Ground.SurvivingTrace
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Second moment of the displacement -/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ContDiff

namespace ThermalCrystals.Ground.Transport
open Interacting

/-- A smooth radial angle profile, equal to one near the origin and zero outside the ball of radius
one half. -/
def twistProfile (z : Phys) : ℝ :=
  Real.smoothTransition (2 - 8 * ‖z‖ ^ 2)

theorem twistProfile_spec :
    ContDiff ℝ ∞ twistProfile ∧
    (∀ x y : Phys, ‖x‖ = ‖y‖ → twistProfile x = twistProfile y) ∧
    (∀ z, 0 ≤ twistProfile z ∧ twistProfile z ≤ 1) ∧
    (∀ z, ‖z‖ < 1 / 4 → twistProfile z = 1) ∧
    (∀ z, 1 / 2 ≤ ‖z‖ → twistProfile z = 0) := by
  refine ⟨Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ))), ?_,
    fun z => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, ?_, ?_⟩
  · intro x y h
    rw [twistProfile, twistProfile, h]
  · intro z h
    apply Real.smoothTransition.one_of_one_le
    nlinarith [norm_nonneg z]
  · intro z h
    apply Real.smoothTransition.zero_of_nonpos
    nlinarith

private theorem twist_sq_formula (ℓ t : ℝ) (f : Phys → ℝ) (z : Phys) :
    ‖twistDisplacement ℓ t f z‖ ^ 2 =
      ℓ ^ 2 * (2 * (1 - Real.cos ((t / ℓ) * f z)) * (z 0 ^ 2 + z 1 ^ 2)) := by
  rw [twistDisplacement, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, localTwist_chord]

set_option maxHeartbeats 800000 in
/-- The displacement is at most `t`, and its square integrated over the unit ball is at least a
constant times `t ^ 2`, uniformly in the scale. -/
theorem twist_second_moment {f : Phys → ℝ} (hf : Continuous f)
    (hb : ∀ z, |f z| ≤ 1) {r : ℝ} (hr : 0 < r) (hone : ∀ z, ‖z‖ < r → f z = 1) :
    ∃ Cmass > (0 : ℝ), ∀ ℓ t : ℝ, 1 ≤ ℓ → 0 ≤ t → t ≤ 1 →
      let d := twistDisplacement ℓ t f
      (∀ᵐ z ∂(volume.restrict (ball (0 : Phys) 1)), ‖d z‖ ≤ t) ∧
      IntegrableOn (fun z => ‖d z‖ ^ 2) (ball (0 : Phys) 1) ∧
      Cmass * t ^ 2 ≤ ∫ z in ball (0 : Phys) 1, ‖d z‖ ^ 2 := by
  let g := fun z : Phys => (4 / Real.pi ^ 2) * f z ^ 2 * (z 0 ^ 2 + z 1 ^ 2)
  have hz (i : Fin 3) : Continuous (fun z : Phys => z i) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hxy := ((hz 0).pow 2).add ((hz 1).pow 2)
  have hg : Continuous g := (continuous_const.mul (hf.pow 2)).mul hxy
  have hgi : IntegrableOn g (ball (0 : Phys) 1) :=
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      ball_subset_closedBall
  have hpos : 0 < ∫ z in ball (0 : Phys) 1, g z := by
    have hg0 (z : Phys) : 0 ≤ g z := by dsimp only [g]; positivity
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ hg0) hgi]
    let a := min r 1 / 2
    have ha : 0 < a := half_pos (lt_min hr one_pos)
    have har : a < r := (half_lt_self (lt_min hr one_pos)).trans_le (min_le_left _ _)
    have ha1 : a < 1 := (half_lt_self (lt_min hr one_pos)).trans_le (min_le_right _ _)
    let x : Phys := EuclideanSpace.single (0 : Fin 3) a
    have hx : ‖x‖ = a := by simp only [x, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos ha]
    have hx0 : x 0 = a := by simp [x, EuclideanSpace.single]
    have hgx : 0 < g x := by
      dsimp only [g]
      rw [hone x (hx.trans_lt har), hx0]
      positivity
    exact (hg.isOpen_support.inter isOpen_ball).measure_pos _
      ⟨x, hgx.ne', by simpa only [mem_ball, dist_zero_right, hx] using ha1⟩
  refine ⟨_, hpos, ?_⟩
  intro ℓ t hℓ ht ht1 d
  have hℓ0 : 0 < ℓ := zero_lt_one.trans_le hℓ
  have hcont : Continuous (fun z => ‖d z‖ ^ 2) := by
    dsimp only [d]
    simp_rw [twist_sq_formula]
    exact continuous_const.mul ((continuous_const.mul (continuous_const.sub
      (Real.continuous_cos.comp (continuous_const.mul hf)))).mul hxy)
  have hi : IntegrableOn (fun z => ‖d z‖ ^ 2) (ball (0 : Phys) 1) :=
    (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      ball_subset_closedBall
  refine ⟨?_, hi, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_ball] with z h
    exact twistDisplacement_le hℓ0 ht (hb z) (le_of_lt (by simpa using h : ‖z‖ < 1))
  · rw [← integral_mul_const]
    have hgi' : Integrable g (volume.restrict (ball (0 : Phys) 1)) := hgi
    refine integral_mono (hgi'.mul_const (t ^ 2)) hi (fun z => ?_)
    let α := (t / ℓ) * f z
    have hα : |α| ≤ Real.pi := by
      rw [show α = (t / ℓ) * f z from rfl, abs_mul, abs_of_nonneg (div_nonneg ht hℓ0.le)]
      exact (mul_le_of_le_one_right (div_nonneg ht hℓ0.le) (hb z)).trans
        (((div_le_one hℓ0).mpr (ht1.trans hℓ)).trans (by linarith [Real.pi_gt_three]))
    have hcos : 4 / Real.pi ^ 2 * α ^ 2 ≤ 2 * (1 - Real.cos α) := by
      linear_combination 2 * Real.cos_le_one_sub_mul_cos_sq hα
    change g z * t ^ 2 ≤ ‖twistDisplacement ℓ t f z‖ ^ 2
    rw [twist_sq_formula]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hcos (by positivity : 0 ≤ z 0 ^ 2 + z 1 ^ 2)) (sq_nonneg ℓ))
    dsimp only [g, α]
    field_simp

end ThermalCrystals.Ground.Transport
