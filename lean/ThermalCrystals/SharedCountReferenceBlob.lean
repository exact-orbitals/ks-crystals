import ThermalCrystals.BlobBudget
import ThermalCrystals.PhysicalSmearChoice

/-! # A common bounded reference root for Coulomb smearing and the trial bank -/
noncomputable section
open MeasureTheory Metric Set RealAnalysis.H1
open scoped ContDiff
namespace ThermalCrystals.PhysicalBoundary
open BlobBudget

/-- A smooth radial probability density with a nonnegative smooth compactly supported square root. -/
theorem radial_unit_root :
    ∃ (u : Phys → ℝ) (η : NeutralSmear), UnitBlob u ∧ GreenSmear 1 η.profile ∧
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
  have hu : UnitBlob u := by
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
  refine ⟨u,η,hu,⟨by norm_num,η.smooth,η.radial,η.nonneg,?_,
    η.smooth.continuous.integrable_of_hasCompactSupport η.compact,η.mass⟩,fun _ => rfl⟩
  intro x hx
  exact hu.root_test.2.2 (subset_tsupport u (fun h => hx (by change u x^2=0; simp [h])))

/-- The same nonnegative root can also supply the uniform row-bank amplitude
and exact radial symmetry on physical space. -/
theorem bounded_radial_unit_root :
    ∃ (u : Phys → ℝ) (U : ℝ) (η : NeutralSmear), UnitBlob u ∧
      (∀ x, |u x| ≤ U) ∧ (∀ x y : Phys, ‖x‖=‖y‖ → u x=u y) ∧
      GreenSmear 1 η.profile ∧ ∀ x, η.profile x = u x^2 := by
  obtain ⟨u,η,hu,smear,square⟩ := radial_unit_root
  obtain ⟨U,bound⟩ := hu.root_test.1.continuous.bddAbove_range_of_hasCompactSupport hu.root_test.2.1
  refine ⟨u,U,η,hu,fun x => ?_,?_,smear,square⟩
  · rw [abs_of_nonneg (hu.root_nonneg x)]
    exact bound (mem_range_self x)
  · intro x y eqn
    have equal := η.radial x y eqn
    rw [square,square] at equal
    nlinarith [hu.root_nonneg x,hu.root_nonneg y]

end ThermalCrystals.PhysicalBoundary
