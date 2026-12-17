import ThermalCrystals.Ground.FirstLiftMixedOrigin
import ThermalCrystals.Ground.GenericAngularCuspGauge

/-! # Multiplying a punctured Cartesian row by the full radial gauge -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff Topology
namespace ThermalCrystals.Ground
open DyadicAssembly ColumnEngine

variable {n : ℕ} {R : ℝ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- This version of the punctured product rule accommodates the
nonhomogeneous exponential and a prescribed derivative coefficient. -/
theorem firstLift_punctured_product {i : Fin n} {f g : Space n → H}
    (base : PartialOn R i f g) (a da : Space n → ℝ)
    (reg : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ a x)
    (der : ∀ x, x ≠ 0 → fderiv ℝ a x (EuclideanSpace.single i 1) = da x)
    (hu : MemLp (fun x => a x • f x) 2 (volume.restrict (ball 0 R)))
    (hv : MemLp (fun x => da x • f x) 2 (volume.restrict (ball 0 R)))
    (hw : MemLp (fun x => a x • g x) 2 (volume.restrict (ball 0 R))) :
    PartialOn R i (fun x => a x • f x) (fun x => da x • f x + a x • g x) := by
  intro φ hφ hc hs h0
  let v := EuclideanSpace.single i (1:ℝ)
  let d := fun x => fderiv ℝ φ x v
  let ψ := a*φ
  have sc : ContDiff ℝ ∞ ψ := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x = 0
    · subst x
      apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h0] with x hx
      simp [ψ,hx]
    · exact ((reg x hx).mul hφ.contDiffAt)
  have ψsub : tsupport ψ ⊆ tsupport φ := tsupport_mul_subset_right
  have id := base ψ sc hc.mul_left (ψsub.trans hs) (fun he => h0 (ψsub he))
  have eqn (x : Space n) : fderiv ℝ ψ x v = da x * φ x + a x * d x := by
    by_cases hx : x = 0
    · subst x
      rw [fderiv_of_notMem_tsupport ℝ (fun he => h0 (ψsub he)),image_eq_zero_of_notMem_tsupport h0,
        show d 0 = 0 by simp [d,fderiv_of_notMem_tsupport ℝ h0]]
      simp
    · have ha := (reg x hx).differentiableAt (by simp)
      rw [fderiv_mul ha (hφ.differentiable (by simp) x)]
      simp only [add_apply,smul_apply,smul_eq_mul,d,v,der x hx]
      ring
  have dC : Continuous d := (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (hφ.continuous_fderiv (by simp))
  have dK := hc.fderiv_apply ℝ v
  have ds : tsupport d ⊆ ball 0 R := (tsupport_fderiv_apply_subset ℝ v).trans hs
  let D := fun x => d x • (a x • f x)
  let E := fun x => φ x • (da x • f x)
  let W := fun x => φ x • (a x • g x)
  have iD : Integrable D := DyadicAssembly.integrable_test_smul measurableSet_ball hu dC dK ds
  have iE : Integrable E := DyadicAssembly.integrable_test_smul measurableSet_ball hv hφ.continuous hc hs
  have iW : Integrable W := DyadicAssembly.integrable_test_smul measurableSet_ball hw hφ.continuous hc hs
  have h₁ (x : Space n) : fderiv ℝ ψ x v • f x = D x+E x := by rw [eqn]; simp only [D,E,smul_smul,add_smul]; rw [mul_comm (d x), mul_comm (φ x), add_comm]
  have h₂ (x : Space n) : ψ x • g x = W x := by simp [ψ,W,smul_smul,mul_comm]
  have h₃ (x : Space n) : φ x • (da x • f x + a x • g x) = E x + W x := smul_add _ _ _
  change (∫ x, fderiv ℝ ψ x v • f x) = -∫ x, ψ x • g x at id
  simp only [h₁,h₂,integral_add iD iE] at id
  change (∫ x, D x) = -∫ x, φ x • (da x • f x + a x • g x)
  simp only [h₃,integral_add iE iW]
  exact eq_neg_of_add_eq_zero_left (by rw [← add_assoc,id,neg_add_cancel])

theorem firstLift_continuous_factor {f : Space n → H}
    (hf : MemLp f 2 (volume.restrict (ball 0 R))) {b : Space n → ℝ} (hb : Continuous b) :
    MemLp (fun x => b x • f x) 2 (volume.restrict (ball 0 R)) := by
  obtain ⟨C,cap⟩ := (isCompact_closedBall (0 : Space n) R).exists_bound_of_continuousOn hb.continuousOn
  have bd : ∀ᵐ x ∂volume.restrict (ball (0 : Space n) R), ‖b x • f x‖ ≤ C * ‖f x‖ := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (cap x (ball_subset_closedBall hx)) (norm_nonneg _)
  exact hf.of_le_mul (hb.aestronglyMeasurable.smul hf.aestronglyMeasurable) bd

theorem firstLift_direction_factor {f : Space n → H} (i : Fin n)
    (hf : MemLp f 2 (volume.restrict (ball 0 R))) :
    MemLp (fun x => cuspDirection i x • f x) 2 (volume.restrict (ball 0 R)) := by
  exact ((cuspDirection_memLp_top i).mono_measure Measure.restrict_le_self).smul hf

/-- Differentiating the full factor produces κr−d. The second
summand in the product rule differentiates the angular coefficient. -/
theorem firstLift_radial_factor_derivative (κ : ℝ) (d : ℕ) (i : Fin n)
    (x : Space n) (hx : x ≠ 0) :
    fderiv ℝ (fun z : Space n => cuspGauge κ z * ‖z‖⁻¹^d) x (EuclideanSpace.single i 1) =
      (cuspDirection i x * cuspGauge κ x * (κ * ‖x‖ - d)) * (‖x‖⁻¹ * ‖x‖⁻¹^d) := by
  have hx' := norm_ne_zero_iff.mpr hx
  have inv : HasDerivAt (fun r : ℝ => r⁻¹^d) (-(d:ℝ)*‖x‖⁻¹^(d+1)) ‖x‖ := by
    have powdiff := hasDerivAt_zpow (-(d:ℤ)) ‖x‖ (Or.inl hx')
    rw [show -(d:ℤ)-1=-((d+1:ℕ):ℤ) by push_cast; ring] at powdiff
    simpa only [zpow_neg,zpow_natCast,Int.cast_neg,Int.cast_natCast,inv_pow] using powdiff
  have exp : HasDerivAt (fun r : ℝ => Real.exp (κ*r)) (Real.exp (κ*‖x‖)*κ) ‖x‖ := by
    simpa using (((hasDerivAt_id ‖x‖).const_mul κ).exp)
  have e := (exp.mul inv).comp_hasFDerivAt x (cusp_norm_hasFDerivAt hx)
  change HasFDerivAt (fun z : Space n => cuspGauge κ z * ‖z‖⁻¹^d) _ x at e
  rw [e.fderiv]
  simp [cuspGauge,cuspDirection,EuclideanSpace.inner_single_right,div_eq_mul_inv,pow_succ]
  <;> field_simp
  <;> ring

end ThermalCrystals.Ground