import ThermalCrystals.Ground.TwoHoleRadialMean

/-! # Interior comparison of nonnegative functions with physical radial reproduction -/

noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff
namespace ThermalCrystals.Ground
open PhysicalBoundary
open private radial_integrable from ThermalCrystals.Ground.TwoHoleRadialMean

/-- Local nonnegative scalar form, after the quadratic periodic background correction. -/
structure PositiveRadialReproduction (a : ℝ) (F : Phys → ℝ) : Prop where
  nonneg : ∀ z, ‖z‖ < a → 0 ≤ F z
  mean : ∀ z {r : ℝ} {ρ : Phys → ℝ}, GreenSmear r ρ → ‖z‖+r < a →
    Integrable (fun t => F (z+t)) (twoHoleRadialLaw ρ) ∧ (∫ t, F (z+t) ∂twoHoleRadialLaw ρ) = F z

private theorem exists_positive_radial_smear {a : ℝ} (ha : 0 < a) :
    ∃ ρ : Phys → ℝ, GreenSmear a ρ ∧ ∀ x : Phys, ‖x‖ < a → 0 < ρ x := by
  let f (x : Phys) := expNegInvGlue (a^2-‖x‖^2)
  have smooth : ContDiff ℝ ∞ f := expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))
  have pos (x : Phys) (hx : ‖x‖<a) : 0 < f x := expNegInvGlue.pos_of_pos (by nlinarith [norm_nonneg x])
  have support : Function.support f ⊆ ball 0 a := by
    intro x hx
    have h : ¬ a^2-‖x‖^2 ≤ 0 := fun he => hx (expNegInvGlue.zero_iff_nonpos.mpr he)
    rw [mem_ball_zero_iff]
    nlinarith [norm_nonneg x]
  have compact := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 a) (support.trans ball_subset_closedBall)
  let m := ∫ x, f x
  have hm : 0 < m := smooth.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    compact (fun _ => expNegInvGlue.nonneg _) (pos 0 (by simpa using ha)).ne'
  let ρ (x : Phys) := m⁻¹*f x
  have hs : ContDiff ℝ ∞ ρ := contDiff_const.mul smooth
  refine ⟨ρ,⟨ha,hs,fun x y h => by simp [ρ,f,h],fun x => mul_nonneg (inv_nonneg.mpr hm.le) (expNegInvGlue.nonneg _),
    fun x hx => support (fun h => hx (by simp [ρ,h])),hs.continuous.integrable_of_hasCompactSupport compact.mul_left,?_⟩,
    fun x hx => mul_pos (inv_pos.mpr hm) (pos x hx)⟩
  change (∫ x, m⁻¹*f x) = 1
  rw [integral_const_mul,show (∫ x, f x)=m from rfl,inv_mul_cancel₀ hm.ne']

private theorem PositiveRadialReproduction.translated {a : ℝ} {F : Phys → ℝ} (h : PositiveRadialReproduction a F)
    (z : Phys) {r : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear r ρ) (hz : ‖z‖+r<a) :
    Integrable (fun t => ρ (t-z)*F t) volume ∧ (∫ t, ρ (t-z)*F t) = F z := by
  obtain ⟨hi,eq⟩ := h.mean z hρ hz
  let f (t : Phys) := ρ t*F (z+t)
  have iF : Integrable f volume := (radial_integrable hρ _).1 hi
  have id (t : Phys) : f (t-z) = ρ (t-z)*F t := by simp [f]
  refine ⟨(iF.comp_sub_right z).congr (ae_of_all _ id), ?_⟩
  rw [← eq,integral_twoHoleRadialLaw hρ]
  exact (integral_congr_ae (ae_of_all _ fun t => (id t).symm)).trans (integral_sub_right_eq_self f z)

/-- A single constant works for every reproduced nonnegative function and every pair of
points in the fixed interior ball. It depends only on the physical chart radius. -/
theorem exists_radial_reproduction_harnack {a : ℝ} (ha : 0 < a) :
    ∃ C ≥ (1:ℝ), ∀ F : Phys → ℝ, PositiveRadialReproduction a F →
      ∀ x y : Phys, ‖x‖ ≤ a/8 → ‖y‖ ≤ a/8 → F x ≤ C*F y := by
  let r := a/8
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨ρ,hρ,-⟩ := exists_positive_radial_smear hr
  obtain ⟨σ,hσ,hsp⟩ := exists_positive_radial_smear (show 0 < 4*r by positivity)
  obtain ⟨L,hL⟩ := hρ.smooth.continuous.bddAbove_range_of_hasCompactSupport hρ.hasCompactSupport'
  obtain ⟨z,hz,hzmin⟩ := (isCompact_closedBall (0:Phys) (3*r)).exists_isMinOn
    (nonempty_closedBall.mpr (by positivity)) hσ.smooth.continuous.continuousOn
  have hzpos : 0 < σ z := hsp _ (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) (by linarith))
  let C := max 1 (L/(σ z))
  have hC : 1 ≤ C := le_max_left _ _
  have hCL : L ≤ C*σ z := (div_le_iff₀ hzpos).mp (le_max_right ..)
  refine ⟨C,hC,?_⟩
  intro F H x y hx hy
  change ‖x‖ ≤ r at hx
  change ‖y‖ ≤ r at hy
  obtain ⟨ix,ex⟩ := H.translated x hρ (by dsimp [r] at *; linarith)
  obtain ⟨iy,ey⟩ := H.translated y hσ (by dsimp [r] at *; linarith)
  have hxx (t : Phys) : ρ (t-x)*F t ≤ C * (σ (t-y)*F t) := by
    by_cases hs : σ (t-y) = 0
    · have hρ0 : ρ (t-x) = 0 := by
        by_contra h0
        have htx := mem_ball_zero_iff.mp (hρ.support_ball h0)
        have hty : ‖t-y‖ ≤ 3*r := by
          have norm := norm_add_le (t-x) (x-y)
          rw [show t-x+(x-y)=t-y by abel] at norm
          linarith [norm_sub_le x y]
        exact (hsp _ (by linarith)).ne' hs
      simp [hs,hρ0]
    · have hty := mem_ball_zero_iff.mp (hσ.support_ball hs)
      have ht : 0 ≤ F t := H.nonneg t (by
        have norm := norm_add_le (t-y) y
        rw [sub_add_cancel] at norm
        dsimp only [r] at *
        linarith)
      have k : ρ (t-x) ≤ C * σ (t-y) := by
        by_cases hn : ρ (t-x) = 0
        · rw [hn]
          exact mul_nonneg (by linarith) (hσ.nonneg _)
        · have htx := mem_ball_zero_iff.mp (hρ.support_ball hn)
          have near : ‖t-y‖ ≤ 3*r := by
            have norm := norm_add_le (t-x) (x-y)
            rw [show t-x+(x-y)=t-y by abel] at norm
            linarith [norm_sub_le x y]
          exact (hL (mem_range_self _)).trans (hCL.trans (mul_le_mul_of_nonneg_left
            (hzmin (mem_closedBall_zero_iff.mpr near)) (by linarith)))
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right k ht
  have comp := integral_mono ix (iy.const_mul C) hxx
  rwa [ex,integral_const_mul,ey] at comp

end ThermalCrystals.Ground
