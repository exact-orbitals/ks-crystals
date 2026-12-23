module

public import ThermalCrystals.GibbsRadialCorePairGain
public import ThermalCrystals.CoulombDilation
public import ThermalCrystals.EuclideanCalculus

/-! Dilation of the smearing function to any length `R`, with a lower bound of order `1/R` for the
short-range kernel near the origin. -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped Convolution ContDiff
namespace ThermalCrystals.Interacting

private theorem scaled_convolution (f g : Phys → ℝ) (A B : ℝ) {t : ℝ} (ht : 0 < t) (x : Phys) :
    ((fun y => A*f (t⁻¹ • y)) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (fun y => B*g (t⁻¹ • y))) x =
      A*B*t^3 * (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) (t⁻¹ • x) := by
  let F := fun y => f y * g (t⁻¹ • x-y)
  calc
    _ = ∫ y, (A*B) * F (t⁻¹ • y) := by
      apply integral_congr_ae
      filter_upwards with y
      change A*f (t⁻¹ • y) * (B*g (t⁻¹ • (x-y))) = _
      simp only [F,smul_sub]
      ring
    _ = _ := by
      rw [integral_const_mul,Measure.integral_comp_inv_smul_of_nonneg volume F ht.le,finrank_phys,smul_eq_mul]
      change _ = A*B*t^3 * ∫ y, F y
      ring

private theorem double_profile_dilated {t : ℝ} (ht : 0 < t) (f : Phys → ℝ) (y : Phys) :
    greenDoubleSmear (dilatedProfile f t) y = greenDoubleSmear f (t⁻¹ • y) / t^3 := by
  let k := (t^3)⁻¹
  change ((fun z => k*f (t⁻¹ • z)) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (fun z => k*f (t⁻¹ • z))) y = _
  rw [scaled_convolution _ _ _ _ ht,show k*k*t^3=k by dsimp [k]; field_simp,div_eq_inv_mul]
  rfl

/-- There is a constant `A` such that for every `R` the smearing function dilated by `A R` has a
short-range kernel of at least `1/(8R)` on the ball of radius `4R`. -/
theorem radial_dilution_profile_shape (η : NeutralSmear) {r : ℝ} (hr : GreenSmear r η.profile) :
    ∃ A ≥ 8, ∀ R > 0, ∃ ζ : NeutralSmear, GreenSmear ((A*r)*R) ζ.profile ∧
      (∀ x, ζ.profile x = ((A*R)^3)⁻¹ * η.profile ((A*R)⁻¹ • x)) ∧
      ∀ y : Phys, 0 < ‖y‖ → ‖y‖ ≤ 4*R → (1/8)/R ≤ shortKernel ζ.profile y := by
  let ρ := greenDoubleSmear η.profile
  have hρ := greenDoubleSmear_data hr
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:Phys) (2*r)).exists_bound_of_continuousOn hρ.smooth.continuous.continuousOn
  let M := max 0 C
  have hM : 0 ≤ M := le_max_left _ _
  have bound (y) : ρ y ≤ M := by
    by_cases hy : y ∈ Metric.closedBall (0:Phys) (2*r)
    · exact (le_abs_self _).trans ((hC y hy).trans (le_max_right _ _))
    · have hz : ρ y = 0 := by
        by_contra hn
        exact hy (Metric.ball_subset_closedBall (hρ.support_ball hn))
      rwa [hz]
  let A := 8*(2*Real.pi*M+1)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A,by dsimp [A]; nlinarith [mul_nonneg Real.pi_pos.le hM],?_⟩
  intro R hR
  let t := A*R
  have ht : 0 < t := mul_pos hA hR
  have hs := hr.dilate ht
  refine ⟨hs.toNeutral,?_,fun _ => rfl,?_⟩
  · convert hs using 1 <;> dsimp [t,GreenSmear.toNeutral]; ring
  · intro y hy hsmall
    have hb := (CoulombDilation.dilated_unit_potential hρ.integrable hρ.nonneg hρ.mass_one hM bound ht y).2
    let F := fun u => greenBareCoulomb u * greenDoubleSmear (dilatedProfile η.profile t) (y-u)
    have conv : (∫ u, F u) = ∫ z : Phys, (ρ (t⁻¹ • z)/t^3)/dist y z := by
      rw [← integral_sub_left_eq_self F volume y]
      apply integral_congr_ae
      filter_upwards with z
      simp only [F,sub_sub_cancel,double_profile_dilated ht,greenBareCoulomb,dist_eq_norm,div_eq_mul_inv,ρ]
      ring
    change (1/8)/R ≤ ‖y‖⁻¹ - ∫ u, F u
    rw [conv]
    have clean : (2*Real.pi*M+1)/t = (1/8)/R := by
      dsimp [t,A]
      field_simp [show 2*Real.pi*M+1 ≠ 0 by positivity]
    rw [clean] at hb
    change (∫ z : Phys, (ρ (t⁻¹ • z)/t^3)/dist y z) ≤ (1/8)/R at hb
    have inv := one_div_le_one_div_of_le hy hsmall
    have ea : 1/(4*R) = 2*((1/8)/R) := by field_simp; norm_num
    rw [ea] at inv
    simp only [one_div] at inv hb ⊢
    linarith

end ThermalCrystals.Interacting
