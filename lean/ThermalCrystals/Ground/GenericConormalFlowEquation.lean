import ThermalCrystals.Ground.GenericConormalTagFormEquation

/-! # The finite-time moved physical chart equation -/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.ColumnEngine
namespace ConormalGenerator
open private dilation_tag_identity from ThermalCrystals.Ground.GenericConormalCoulombTransport

/-- Spatial length scale of the true three-dimensional linear flow. -/
def scale : ConormalGenerator → ℝ → ℝ
  | .dilation,t => Real.exp t
  | .rotation _,_ => 1

theorem scale_pos (V : ConormalGenerator) (t : ℝ) : 0<V.scale t := by cases V <;> simp [scale,Real.exp_pos]

theorem flow_inverse (V : ConormalGenerator) (t : ℝ) (x : Phys) : V.flow t (V.flow (-t) x)=x := by
  cases V with
  | dilation => simp [flow,smul_smul,Real.exp_neg]
  | rotation j => simpa only [flow,neg_neg] using rotationFlow_reverse j (-t) x

private theorem flow_test {U : Set Phys} (V : ConormalGenerator) (t : ℝ) (φ : Phys → ℝ)
    (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hu : tsupport φ⊆V.flow t ⁻¹' U) :
    ContDiff ℝ ∞ (φ ∘ V.flow (-t)) ∧ HasCompactSupport (φ ∘ V.flow (-t)) ∧ tsupport (φ ∘ V.flow (-t))⊆U := by
  have smooth : ContDiff ℝ ∞ (V.flow (-t)) := by
    cases V with
    | dilation => exact (Real.exp (-t) • (ContinuousLinearMap.id ℝ Phys) : Phys →L[ℝ] Phys).contDiff
    | rotation j => exact (rotationFlow j (-t)).toContinuousLinearEquiv.contDiff
  refine ⟨hs.comp smooth,?_,fun x hx => ?_⟩
  · cases V with
    | dilation => exact hc.comp_smul (Real.exp_ne_zero _)
    | rotation j => exact hc.comp_homeomorph (rotationFlow j (-t)).toHomeomorph
  · have h := hu (tsupport_comp_subset_preimage φ smooth.continuous hx)
    change V.flow t (V.flow (-t) x) ∈ U at h
    rwa [flow_inverse] at h

private theorem moved_tag (V : ConormalGenerator) (t Z : ℝ) (φ : Phys → ℝ) (hs : ContDiff ℝ ∞ φ) (f : Phys → ℂ) :
    (∫ x : Phys, tagCoulombTest (V.scale t*Z) φ x • f (V.flow t x)) =
      (V.scale t)⁻¹ • ∫ x : Phys, tagCoulombTest Z (φ ∘ V.flow (-t)) x • f x := by
  cases V with
  | dilation =>
    simp only [scale,flow]
    rw [dilation_test_change f _ t,←integral_smul]
    apply integral_congr_ae (.of_forall fun x => ?_)
    rw [smul_smul,dilation_tag_identity hs Z,show dilation.flow (-t)=(fun y : Phys => Real.exp (-t) • y) from rfl,Real.exp_neg]
    rfl
  | rotation j =>
    simp only [scale,flow,one_mul,inv_one,one_smul,rotation_test_change f j _ t]
    apply integral_congr_ae (.of_forall fun x => ?_)
    rw [show (rotation j).flow (-t)=(rotationFlow j (-t) : Phys → Phys) from rfl]
    simp only [tagCoulombTest,Function.comp_apply,rotation_laplacian hs,LinearIsometryEquiv.norm_map]

private theorem moved_form (V : ConormalGenerator) (t : ℝ) (φ : Phys → ℝ) (f : Phys → ℂ) :
    (∫ x : Phys, φ x • ((V.scale t)^2 • f (V.flow t x))) =
      (V.scale t)⁻¹ • ∫ x : Phys, φ (V.flow (-t) x) • f x := by
  cases V with
  | rotation j => simpa [scale,flow] using rotation_test_change f j φ t
  | dilation =>
    simp only [scale,flow]
    rw [show (∫ x : Phys, φ x • ((Real.exp t)^2 • f (Real.exp t • x)))=
        (Real.exp t)^2 • (∫ x : Phys, φ x • f (Real.exp t • x)) from by
          rw [←integral_smul];apply integral_congr_ae (.of_forall fun _ => smul_comm ..)]
    rw [dilation_test_change f φ t,←integral_smul,←integral_smul]
    apply integral_congr_ae (.of_forall fun x => ?_)
    simp only [smul_smul]
    congr 1
    rw [←mul_assoc,←Real.exp_nat_mul,←Real.exp_add]
    rw [show (2:ℕ)*t+-3*t= -t by push_cast;ring,Real.exp_neg]

/-- Every compact test in the pulled-back chart has a genuine transported
equation obtained from the unshifted one. The bare charge acquires one scale
factor; the native spectator/transverse form acquires two. The residual carries
the exact three-dimensional Jacobian and uses the inverse flow on the test. -/
theorem moved_form_equation {Q H : Type*} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (V : ConormalGenerator) (t : ℝ)
    (E : Q →L[ℂ] H) {U : Set Phys} (Z : ℝ) (F : Phys → Q →L⋆[ℂ] Q →L[ℂ] ℂ)
    (u : Phys → Q) (S : (Phys → ℝ) → Q → ℂ) (base : TagFormEquation E U Z F u S) :
    TagFormEquation E (V.flow t ⁻¹' U) (V.scale t*Z)
      (fun x => (((V.scale t)^2 : ℝ) : ℂ) • F (V.flow t x)) (u ∘ V.flow t)
      (fun φ a => (V.scale t)⁻¹ • S (φ ∘ V.flow (-t)) a) := by
  intro φ hs hc hu a
  obtain ⟨ss,cc,inside⟩ := flow_test V t φ hs hc hu
  have law := base _ ss cc inside a
  have p := moved_tag V t Z φ hs (fun x => inner ℂ (E a) (E (u x)))
  have q := moved_form V t φ (fun x => F x a (u x))
  simp only [Function.comp_apply,smul_apply,Complex.coe_smul]
  exact (congrArg₂ (·+·) p q).trans ((smul_add ..).symm.trans (congrArg ((V.scale t)⁻¹ • ·) law))

end ConormalGenerator
end ThermalCrystals.Ground.ColumnEngine
