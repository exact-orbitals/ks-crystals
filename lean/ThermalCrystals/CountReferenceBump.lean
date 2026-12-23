module

public import ThermalCrystals.BumpProfile
public import ThermalCrystals.SmearRadius

/-! # A smooth radial orbital with compact support -/

@[expose] public noncomputable section
open MeasureTheory Metric Set RealAnalysis.H1
open scoped ContDiff
namespace ThermalCrystals.Interacting
open Crowding

/-- A smooth radial probability density with a nonnegative smooth compactly supported square
root. -/
theorem radial_unit_root :
    ∃ (u : Phys → ℝ) (η : NeutralSmear), UnitBump u ∧ GreenSmear 1 η.profile ∧
      ∀ x, η.profile x = u x ^ 2 := by
  obtain ⟨ρ,hρ⟩ := small_green_smear (a:=1/2) (by norm_num)
  obtain ⟨x,hx⟩ : ∃ x, ρ.profile x ≠ 0 := by
    by_contra! hz
    have eq : ρ.profile = fun _ => 0 := funext hz
    have hm := ρ.mass
    simp [eq] at hm
  let m := ∫ x, ρ.profile x ^ 2
  have compact := ρ.compact.comp_left (g:=fun s : ℝ => s^2) (by norm_num)
  have hm : 0 < m := (ρ.smooth.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    compact (fun _ => sq_nonneg _) (pow_ne_zero 2 hx)
  let k := (Real.sqrt m)⁻¹
  let u : Phys → ℝ := fun x => k * ρ.profile x
  have hu : UnitBump u := by
    constructor
    · refine ⟨contDiff_const.mul ρ.smooth,ρ.compact.mul_left,tsupport_mul_subset_right.trans ?_⟩
      exact (closure_minimal (hρ.support_ball.trans ball_subset_closedBall) isClosed_closedBall).trans
        (closedBall_subset_ball (by norm_num))
    · exact fun x => mul_nonneg (by dsimp [k]; positivity) (ρ.nonneg x)
    · change (∫ x, (k*ρ.profile x)^2) = 1
      simp_rw [mul_pow]
      rw [integral_const_mul]
      change k^2*m = 1
      dsimp only [k]
      rw [inv_pow,Real.sq_sqrt hm.le,inv_mul_cancel₀ hm.ne']
  let η : NeutralSmear := {
    profile := fun x => u x ^ 2
    smooth := hu.root_test.1.pow 2
    nonneg := fun _ => sq_nonneg _
    radial := fun x y h => by simp [u,ρ.radial x y h]
    compact := hu.root_test.2.1.comp_left (g:=fun s:ℝ => s^2) (by norm_num)
    mass := hu.mass }
  refine ⟨u,η,hu,⟨by norm_num,η.smooth,η.radial,η.nonneg,?_,η.mass⟩,fun _ => rfl⟩
  intro x hx
  exact hu.root_test.2.2 (subset_tsupport u (fun h => hx (by change u x^2=0; simp [h])))

/-- There is a bounded orbital whose square is a radial smearing profile. -/
theorem bounded_unit_root :
    ∃ (u : Phys → ℝ) (U : ℝ) (η : NeutralSmear), UnitBump u ∧
      (∀ x, |u x| ≤ U) ∧
      GreenSmear 1 η.profile ∧ ∀ x, η.profile x = u x^2 := by
  obtain ⟨u,η,hu,smear,square⟩ := radial_unit_root
  obtain ⟨U,bound⟩ := hu.root_test.1.continuous.bddAbove_range_of_hasCompactSupport hu.root_test.2.1
  refine ⟨u,U,η,hu,fun x => ?_,smear,square⟩
  rw [abs_of_nonneg (hu.root_nonneg x)]
  exact bound (mem_range_self x)

end ThermalCrystals.Interacting
