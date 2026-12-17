import Mathlib

/-! # A compact radial averaging kernel and its flux primitive in arbitrary dimension -/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff Topology

namespace ThermalCrystals.Ground.HarmonicGrowth

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

private def profile : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩

/-- Smooth radial weight of strictly positive mass, fixed independently of the harmonic function. -/
def weight {n : ℕ} (x : Space n) : ℝ := profile (‖x‖^2)

/-- The gradient of this compact primitive is `-2 weight(x) x`. -/
def flux {n : ℕ} (x : Space n) : ℝ := ∫ t in ‖x‖^2..2, profile t

private def primitive (s : ℝ) := ∫ t in s..2, profile t

private theorem primitive_deriv (s : ℝ) : HasDerivAt primitive (-profile s) s :=
  intervalIntegral.integral_hasDerivAt_left (profile.continuous.intervalIntegrable _ _)
    profile.continuous.stronglyMeasurable.stronglyMeasurableAtFilter profile.continuous.continuousAt

theorem smooth_weight {n : ℕ} : ContDiff ℝ ∞ (@weight n) :=
  profile.contDiff.comp (contDiff_norm_sq ℝ)

theorem flux_fderiv {n : ℕ} (x v : Space n) :
    fderiv ℝ flux x v = -2 * weight x * inner ℝ x v := by
  have h := (primitive_deriv (‖x‖^2)).hasFDerivAt.comp x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  change fderiv ℝ (primitive ∘ fun z : Space n => ‖z‖^2) x v = _
  rw [h.fderiv]
  simp [weight,smul_eq_mul]
  ring

theorem flux_differentiable {n : ℕ} : Differentiable ℝ (@flux n) := by
  intro x
  change DifferentiableAt ℝ (primitive ∘ fun z : Space n => ‖z‖^2) x
  exact ((primitive_deriv (‖x‖^2)).hasFDerivAt.comp x (hasStrictFDerivAt_norm_sq x).hasFDerivAt).differentiableAt

private theorem profile_outside {s : ℝ} (h : 2 ≤ s) : profile s = 0 := by
  apply profile.zero_of_le_dist
  simpa [profile,Real.dist_eq,abs_of_nonneg (by linarith : 0 ≤ s)] using h

theorem compact_weight {n : ℕ} : HasCompactSupport (@weight n) := by
  refine (isCompact_closedBall (0:Space n) 2).of_isClosed_subset isClosed_closure
    (closure_minimal ?_ isClosed_closedBall)
  intro x hx
  by_contra hn
  have lt : 2 < ‖x‖ := lt_of_not_ge (fun h => hn (mem_closedBall_zero_iff.mpr h))
  exact hx (profile_outside (by nlinarith [sq_nonneg (‖x‖-1)]))

theorem compact_flux {n : ℕ} : HasCompactSupport (@flux n) := by
  refine (isCompact_closedBall (0:Space n) 2).of_isClosed_subset isClosed_closure
    (closure_minimal ?_ isClosed_closedBall)
  intro x hx
  by_contra hn
  have lt : 2 < ‖x‖ := lt_of_not_ge (fun h => hn (mem_closedBall_zero_iff.mpr h))
  have le : 2 ≤ ‖x‖^2 := by nlinarith [sq_nonneg (‖x‖-1)]
  apply hx
  unfold flux
  calc (∫ t in ‖x‖^2..2, profile t) = ∫ _ in ‖x‖^2..2, (0:ℝ) := by
         apply intervalIntegral.integral_congr
         intro t ht
         rw [uIcc_comm,uIcc_of_le le] at ht
         exact profile_outside ht.1
       _ = 0 := by simp

theorem weight_mass_pos (n : ℕ) : 0 < ∫ x : Space n, weight x := by
  apply integral_pos_of_integrable_nonneg_ne_zero smooth_weight.continuous
    (smooth_weight.continuous.integrable_of_hasCompactSupport compact_weight)
    (fun x => profile.nonneg) (x := (0 : Space n))
  have h := profile.one_of_mem_closedBall (mem_closedBall_self profile.rIn_pos.le)
  simpa only [weight,norm_zero,ne_eq,zero_pow (by decide : 2 ≠ 0),h] using one_ne_zero

end ThermalCrystals.Ground.HarmonicGrowth
