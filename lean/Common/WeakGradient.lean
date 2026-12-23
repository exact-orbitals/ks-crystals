module

public import Mathlib

/-!
# Weak gradients of real functions on ℝ³

The weak gradient is defined by integration by parts against smooth compactly supported functions.
-/

@[expose] public section

open MeasureTheory Filter InnerProductSpace
open scoped ContDiff InnerProductSpace

namespace RealAnalysis.WeakGradient

/-- Three-dimensional Euclidean space. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)
/-- Lebesgue measure on `ℝ³`. -/
noncomputable abbrev vol3 : Measure R3 := volume

/-- The weak-gradient predicate, with respect to Lebesgue volume. -/
def HasWeakGradient (f : R3 → ℝ) (g : R3 → R3) : Prop :=
  ∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ v : R3,
    ∫ x, f x * fderiv ℝ φ x v = - ∫ x, ⟪g x, v⟫_ℝ * φ x

theorem continuous_fderiv_apply {φ : R3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (v : R3) :
    Continuous (fun x => fderiv ℝ φ x v) :=
  (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
    (hφ.continuous_fderiv (by simp))

/-- For locally integrable `f` and a test function `φ`, the product of `f` with a directional
derivative of `φ` is integrable. -/
theorem integrable_test_direction {f φ : R3 → ℝ} (hf : LocallyIntegrable f vol3)
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (v : R3) :
    Integrable (fun x => f x * fderiv ℝ φ x v) vol3 := by
  have h := hf.integrable_smul_left_of_hasCompactSupport (continuous_fderiv_apply hφ v)
    (hcs.fderiv_apply ℝ v)
  simpa only [smul_eq_mul, mul_comm] using h

private theorem inner_weight (v w : R3) (c : ℝ) :
    ⟪v, c • w⟫_ℝ = ⟪w, v⟫_ℝ * c := by
  rw [real_inner_smul_right, real_inner_comm w v, mul_comm]

/-- For a locally integrable field `g` and a continuous compactly supported `φ`, the product of a
component of `g` with `φ` is integrable. -/
theorem integrable_gradient_test {g : R3 → R3} {φ : R3 → ℝ}
    (hg : LocallyIntegrable g vol3) (hφ : Continuous φ) (hcs : HasCompactSupport φ) (v : R3) :
    Integrable (fun x => ⟪g x, v⟫_ℝ * φ x) vol3 := by
  have hInt : Integrable (fun x : R3 => φ x • g x) vol3 :=
    hg.integrable_smul_left_of_hasCompactSupport hφ hcs
  let L : R3 →L[ℝ] ℝ := innerSL ℝ v
  have hL : Integrable (L ∘ fun x : R3 => φ x • g x) vol3 :=
    L.integrable_comp hInt
  change Integrable (fun x : R3 => ⟪v, φ x • g x⟫_ℝ) vol3 at hL
  have hEq : (fun x : R3 => ⟪v, φ x • g x⟫_ℝ) =
      (fun x : R3 => ⟪g x, v⟫_ℝ * φ x) := funext (fun x => inner_weight v (g x) (φ x))
  rwa [hEq] at hL

/-- The classical gradient of a smooth function is its weak gradient. -/
theorem classical_hasWeakGradient {f : R3 → ℝ} (hf : ContDiff ℝ ∞ f) :
    HasWeakGradient f (gradient f) := by
  intro φ hφ hcs v
  have hfi : LocallyIntegrable f vol3 := hf.continuous.locallyIntegrable
  have hdi : LocallyIntegrable (fun x => fderiv ℝ f x v) vol3 :=
    (continuous_fderiv_apply hf v).locallyIntegrable
  have h₁ : Integrable (fun x => fderiv ℝ f x v * φ x) vol3 := by
    simpa only [smul_eq_mul, mul_comm] using
      hdi.integrable_smul_left_of_hasCompactSupport hφ.continuous hcs
  have h₂ := integrable_test_direction hfi hφ hcs v
  have h₃ : Integrable (fun x => f x * φ x) vol3 := by
    simpa only [smul_eq_mul, mul_comm] using
      hfi.integrable_smul_left_of_hasCompactSupport hφ.continuous hcs
  simpa only [inner_gradient_left] using
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h₁ h₂ h₃
      (fun x _ => (hf.differentiable (by simp)).differentiableAt)
      (fun x _ => (hφ.differentiable (by simp)).differentiableAt)

end RealAnalysis.WeakGradient
