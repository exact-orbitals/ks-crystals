import ThermalCrystals.Ground.TwoHoleAmplitudeField
import ThermalCrystals.Ground.TwoHoleGreenAverage
import ThermalCrystals.LocalBlobGatedWindow

/-! # Physical Coulomb Hessians under supercell scaling -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff Topology Convolution

namespace ThermalCrystals.Ground

open PhysicalBoundary

open private GreenLocalRepresentative.pointwise_scale greenProjection_supercell isOpen_greenOffPole
  green_ball_offPole greenProjection_openQuotient greenProjection_sub greenProjection_zero
  from ThermalCrystals.GreenLocalRepresentative

/-- The physical (bilinear) Hessian, viewed as an operator into the physical dual. -/
def twoHoleHessian (f : Phys → ℝ) (x : Phys) := fderiv ℝ (fderiv ℝ f) x

private theorem hessian_congr {f g : Phys → ℝ} {x : Phys} (h : f =ᶠ[𝓝 x] g) :
    twoHoleHessian f x = twoHoleHessian g x := (h.fderiv (𝕜 := ℝ)).fderiv_eq

private theorem hessian_scale (a : ℝ) (f : Phys → ℝ) (x : Phys) :
    twoHoleHessian (fun z => a * f (a • z)) x = (a^3) • twoHoleHessian f (a • x) := by
  let F (z : Phys) := f (a • z)
  have e₁ : fderiv ℝ (fun z => a * f (a • z)) =
      fun z => a^2 • fderiv ℝ f (a • z) := by
    change fderiv ℝ (a • F) = _
    rw [fderiv_const_smul_field]
    funext z
    change a • fderiv ℝ (fun y => f (a • y)) z = _
    rw [fderiv_comp_smul, smul_smul, pow_two]
  unfold twoHoleHessian
  rw [e₁]
  change fderiv ℝ ((a^2) • (fun y => fderiv ℝ f (a • y))) x = _
  rw [fderiv_const_smul_field (𝕜 := ℝ) (f := fun y : Phys => fderiv ℝ f (a • y)) (a^2), Pi.smul_apply, fderiv_comp_smul, smul_smul, pow_succ a 2]

private theorem hessian_continuousOn {f : Phys → ℝ} {U : Set Phys}
    (hf : ContDiffOn ℝ ∞ f U) (hU : IsOpen U) : ContinuousOn (twoHoleHessian f) U :=
  (hf.fderiv_of_isOpen hU (m := ∞) (by simp)).continuousOn_fderiv_of_isOpen hU (by simp)

/-- The bare Coulomb Hessian has its exact inverse-cube spatial homogeneity. -/
theorem twoHole_bareHessian_bound :
    ∃ C ≥ (0:ℝ), ∀ x : Phys, x ≠ 0 → ‖twoHoleHessian greenBareCoulomb x‖ ≤ ‖x‖⁻¹^3 * C := by
  let U := ({0}ᶜ : Set Phys)
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have smooth : ContDiffOn ℝ ∞ greenBareCoulomb U :=
    (contDiffOn_id.norm ℝ (fun x (hx : x ∈ U) => hx)).inv
      (fun x (hx : x ∈ U) => norm_ne_zero_iff.mpr hx)
  have hsub : sphere (0:Phys) 1 ⊆ U := fun x hx => by
    change x ≠ 0
    rintro rfl
    simp only [mem_sphere, dist_self, zero_ne_one] at hx
  have hs : ContinuousOn (fun x : Phys => ‖twoHoleHessian greenBareCoulomb x‖) (sphere 0 1) :=
    ((@continuous_norm (Phys →L[ℝ] (Phys →L[ℝ] ℝ)) _).comp_continuousOn (hessian_continuousOn smooth hU)).mono hsub
  obtain ⟨B, hB⟩ := (isCompact_sphere (0:Phys) 1).bddAbove_image hs
  refine ⟨max 0 B, le_max_left _ _, ?_⟩
  intro x hx
  let a := ‖x‖⁻¹
  have ha : 0 < a := inv_pos.mpr (norm_pos_iff.mpr hx)
  have hu : a • x ∈ sphere (0:Phys) 1 := by
    rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg ha.le, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have bare : (fun y => a * greenBareCoulomb (a • y)) = greenBareCoulomb := by
    funext y
    rw [greenBareCoulomb, norm_smul, Real.norm_of_nonneg ha.le, mul_inv_rev]
    change a * (‖y‖⁻¹ * a⁻¹) = ‖y‖⁻¹
    field_simp
  have eqn := hessian_scale a greenBareCoulomb x
  rw [bare] at eqn
  rw [eqn]
  refine (ContinuousLinearMap.opNorm_smul_le (a^3) (twoHoleHessian greenBareCoulomb (a • x))).trans ?_
  rw [Real.norm_of_nonneg (pow_nonneg ha.le _)]
  exact mul_le_mul_of_nonneg_left ((hB (mem_image_of_mem _ hu)).trans (le_max_right 0 B)) (pow_nonneg ha.le _)

/-- Smoothing the Euclidean Coulomb singularity leaves the inverse-sixth-power bound
for the squared Hessian, uniformly at all physical displacements including the origin. -/
theorem twoHole_euclideanSmear_hessian {r : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear r ρ) :
    ∃ B ≥ (0:ℝ), ∀ x : Phys,
      ‖twoHoleHessian (greenBareCoulomb ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ) x‖^2 ≤
        B * ((1+‖x‖^2)⁻¹)^3 := by
  let F := greenBareCoulomb ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ
  let R := max r 1
  obtain ⟨C, hC, hc⟩ := twoHole_bareHessian_bound
  have smooth : ContDiff ℝ ∞ F := bare_smear_smooth hρ
  have hf : Continuous (twoHoleHessian F) :=
    (smooth.fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp)
  have hf2 : Continuous (fun x : Phys => ‖twoHoleHessian F x‖^2) := ((@continuous_norm (Phys →L[ℝ] (Phys →L[ℝ] ℝ)) _).comp hf).pow 2
  obtain ⟨P, hP⟩ := (isCompact_closedBall (0:Phys) R).bddAbove_image hf2.continuousOn
  let B := max (max 0 P * (1+R^2)^3) (8*C^2)
  refine ⟨B, le_trans (by positivity : 0 ≤ 8*C^2) (le_max_right _ _), ?_⟩
  intro x
  change ‖twoHoleHessian F x‖^2 ≤ _
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  by_cases hx : ‖x‖ ≤ R
  · have hxR : x ∈ closedBall (0:Phys) R := mem_closedBall_zero_iff.mpr hx
    have b := (hP (mem_image_of_mem _ hxR)).trans (le_max_right 0 P)
    have hd : (1+‖x‖^2)^3 ≤ (1+R^2)^3 := by gcongr
    exact (mul_le_mul b hd (by positivity) (le_max_left 0 P)).trans (le_max_left _ _)
  · have hx1 : 1 ≤ ‖x‖ := (le_max_right r 1).trans (le_of_not_ge hx)
    have hx0 : 0 < ‖x‖ := zero_lt_one.trans_le hx1
    have hxr : r < ‖x‖ := (le_max_left r 1).trans_lt (lt_of_not_ge hx)
    have eqn : F =ᶠ[𝓝 x] greenBareCoulomb := by
      filter_upwards [isOpen_lt continuous_const continuous_norm |>.mem_nhds hxr] with z hz
      exact (sub_eq_zero.mp (pointShort_zero_outside newtonEnclosedMassLaw hρ hz.le)).symm
    rw [hessian_congr eqn]
    have h₁ := pow_le_pow_left₀ (norm_nonneg (twoHoleHessian greenBareCoulomb x)) (hc x (norm_pos_iff.mp hx0)) 2
    have h₂ : 1+‖x‖^2 ≤ 2*‖x‖^2 := by nlinarith [one_le_pow₀ hx1 (n := 2)]
    calc
      _ ≤ (‖x‖⁻¹^3*C)^2 * ((2*‖x‖^2)^3) :=
        mul_le_mul h₁ (pow_le_pow_left₀ (by positivity) h₂ _) (by positivity) (by positivity)
      _ = 8*C^2 := by field_simp; ring
      _ ≤ _ := le_max_right _ _


end ThermalCrystals.Ground
