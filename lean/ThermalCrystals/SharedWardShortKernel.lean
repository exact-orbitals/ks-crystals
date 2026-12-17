import ThermalCrystals.GreenSmearing
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! The short electronic mark is the gradient of the double-smear residual.
Its sign and inverse-square domination both come from the enclosed mass law. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology
namespace ThermalCrystals.SharedWard

private theorem short_radial (hN : NewtonEnclosedMassLaw) {a : ℝ} {η : Phys → ℝ}
    (hη : GreenSmear a η) (x y : Phys) (he : ‖x‖ = ‖y‖) :
    shortKernel η x = shortKernel η y := by
  by_cases hx : x=0
  · have hy : y=0 := norm_eq_zero.mp (by simpa [hx] using he.symm)
    simp [hx,hy]
  have hy : y ≠ 0 := norm_pos_iff.mp (he ▸ norm_pos_iff.mpr hx)
  let hs := (hN (greenDoubleSmear_data hη)).1
  simp only [shortKernel,greenBareCoulomb,hs x hx,hs y hy,he]

/-- A Cartesian gradient estimate on every direction of the physical
Euclidean chart. Only the radial Newton law is used as input. -/
theorem short_gradient_le (hN : NewtonEnclosedMassLaw) {a : ℝ} {η : Phys → ℝ}
    (hη : GreenSmear a η) {x : Phys} (hx : x ≠ 0) :
    ‖gradient (shortKernel η) x‖ ≤ 1 / ‖x‖^2 := by
  let e : Phys := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  let R (r : ℝ) := shortKernel η (r • e)
  have ri : shortKernel η = R ∘ norm := by
    funext y
    exact short_radial hN hη y (‖y‖ • e) (by simp [norm_smul,he])
  have hρ := greenDoubleSmear_data hη
  let m := greenEnclosedMass (greenDoubleSmear η) ‖x‖
  have h0 : 0 ≤ m := integral_nonneg (fun y => hρ.nonneg y)
  have h1 : m ≤ 1 := (setIntegral_le_integral hρ.integrable (ae_of_all _ fun y => hρ.nonneg y)).trans_eq hρ.mass_one
  have hr : HasDerivAt R (-(1-m)/‖x‖^2) ‖x‖ := shortKernel_derivative hN hη he (norm_pos_iff.mpr hx)
  have hd := hr.comp_hasFDerivAt x (((contDiffAt_norm ℝ (n:=1) hx).differentiableAt one_ne_zero).hasFDerivAt)
  have nh : ‖fderiv ℝ (norm : Phys → ℝ) x‖ ≤ 1 :=
    by simpa only [NNReal.coe_one] using norm_fderiv_le_of_lipschitz ℝ (C:=1) (x₀:=x) (f:=(norm : Phys → ℝ)) lipschitzWith_one_norm
  rw [gradient, (InnerProductSpace.toDual ℝ Phys).symm.norm_map,ri,hd.fderiv,norm_smul,Real.norm_eq_abs,
    abs_div,abs_neg,abs_of_nonneg (sub_nonneg.mpr h1),abs_of_nonneg (sq_nonneg _)]
  apply (mul_le_of_le_one_right (div_nonneg (sub_nonneg.mpr h1) (sq_nonneg _)) nh).trans
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

end ThermalCrystals.SharedWard
