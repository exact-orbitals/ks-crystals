import ThermalCrystals.GibbsRadialCorePairGain
import ThermalCrystals.CoulombBlobComparison

/-! # Exact physical dilation of the radial Gibbs trial -/
noncomputable section
open MeasureTheory Set
open scoped Convolution ContDiff
namespace ThermalCrystals.PhysicalBoundary

private def dilateProfile (t : ℝ) (f : Phys → ℝ) (x : Phys) := (t^3)⁻¹ * f (t⁻¹ • x)

private theorem profile_dilated {t r : ℝ} (ht : 0 < t) {f : Phys → ℝ} (hf : GreenSmear r f) :
    GreenSmear (t*r) (dilateProfile t f) := by
  have hs : ContDiff ℝ ∞ (fun x : Phys => t⁻¹ • x) := by fun_prop
  have smooth : ContDiff ℝ ∞ (dilateProfile t f) := contDiff_const.mul (hf.smooth.comp hs)
  refine ⟨mul_pos ht hf.radius_pos,smooth,?_,fun x => mul_nonneg (by positivity) (hf.nonneg _),?_,?_,?_⟩
  · intro x y h
    apply congrArg ((t^3)⁻¹ * ·)
    apply hf.radial
    simp only [norm_smul,h]
  · intro x hx
    have hn : f (t⁻¹ • x) ≠ 0 := fun h => hx (by simp [dilateProfile,h])
    have hb := mem_ball_zero_iff.mp (hf.support_ball hn)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),← div_eq_inv_mul] at hb
    exact mem_ball_zero_iff.mpr (by nlinarith [(div_lt_iff₀ ht).mp hb])
  · change Integrable (fun y => (t^3)⁻¹ * f (t⁻¹ • y)) volume
    simpa only [div_eq_inv_mul] using (CoulombBlobComparison.dilated_unit_mass ht hf.integrable hf.mass_one).1
  · simpa only [dilateProfile,div_eq_inv_mul] using (CoulombBlobComparison.dilated_unit_mass ht hf.integrable hf.mass_one).2

private def fromProfile {r : ℝ} {f : Phys → ℝ} (h : GreenSmear r f) : NeutralSmear where
  profile := f
  smooth := h.smooth
  nonneg := h.nonneg
  radial := h.radial
  compact := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Phys) r)
    (h.support_ball.trans Metric.ball_subset_closedBall)
  mass := h.mass_one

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
    greenDoubleSmear (dilateProfile t f) y = greenDoubleSmear f (t⁻¹ • y) / t^3 := by
  let k := (t^3)⁻¹
  change ((fun z => k*f (t⁻¹ • z)) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (fun z => k*f (t⁻¹ • z))) y = _
  rw [scaled_convolution _ _ _ _ ht,show k*k*t^3=k by dsimp [k]; field_simp,div_eq_inv_mul]
  rfl

/-- A single dimensionless choice of relative blob radius works at every
physical scale. The gain per pair is inverse length, as required for the
quadratic count gain to dominate a gate cost of order inverse length squared. -/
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
  have hs := profile_dilated ht hr
  refine ⟨fromProfile hs,?_,fun _ => rfl,?_⟩
  · convert hs using 1 <;> dsimp [t,fromProfile] <;> ring
  · intro y hy hsmall
    have hb := (CoulombBlobComparison.dilated_unit_potential hρ.integrable hρ.nonneg hρ.mass_one hM bound ht y).2
    let F := fun u => greenBareCoulomb u * greenDoubleSmear (dilateProfile t η.profile) (y-u)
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
      <;> ring
    rw [clean] at hb
    change (∫ z : Phys, (ρ (t⁻¹ • z)/t^3)/dist y z) ≤ (1/8)/R at hb
    have inv := one_div_le_one_div_of_le hy hsmall
    have ea : 1/(4*R) = 2*((1/8)/R) := by field_simp <;> norm_num
    rw [ea] at inv
    simp only [one_div] at inv hb ⊢
    linarith

end ThermalCrystals.PhysicalBoundary
