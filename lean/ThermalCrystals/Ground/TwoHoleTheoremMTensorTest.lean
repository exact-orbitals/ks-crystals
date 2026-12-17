import ThermalCrystals.Ground.TwoHoleTheoremMReceiverTests

/-! # Theorem M: physical tensor tests for the weak projected equation -/

noncomputable section

open Set
open scoped ContDiff

namespace ThermalCrystals.Ground

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The real product test used to extract the receiver form at fixed first-tag
test. It tests the weak equation on the actual product chart. -/
def twoHoleTheoremMTensor (ψ : E → ℝ) (φ : F → ℝ) (z : E × F) : ℝ :=
  ψ z.1 * φ z.2

theorem twoHoleTheoremMTensor_smooth {ψ : E → ℝ} {φ : F → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (twoHoleTheoremMTensor ψ φ) :=
  (hψ.comp contDiff_fst).mul (hφ.comp contDiff_snd)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem twoHoleTheoremMTensor_tsupport (ψ : E → ℝ) (φ : F → ℝ) :
    tsupport (twoHoleTheoremMTensor ψ φ) ⊆ tsupport ψ ×ˢ tsupport φ := by
  apply closure_minimal _ ((isClosed_tsupport ψ).prod (isClosed_tsupport φ))
  intro z hz
  have hz' : ψ z.1 * φ z.2 ≠ 0 := hz
  exact ⟨subset_tsupport ψ (left_ne_zero_of_mul hz'),
    subset_tsupport φ (right_ne_zero_of_mul hz')⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem twoHoleTheoremMTensor_compact {ψ : E → ℝ} {φ : F → ℝ}
    (hψ : HasCompactSupport ψ) (hφ : HasCompactSupport φ) :
    HasCompactSupport (twoHoleTheoremMTensor ψ φ) :=
  (hψ.prod hφ).of_isClosed_subset (isClosed_tsupport _) (twoHoleTheoremMTensor_tsupport ψ φ)

private theorem fderiv_tensor {ψ : E → ℝ} {φ : F → ℝ} (hψ : Differentiable ℝ ψ)
    (hφ : Differentiable ℝ φ) (z : E × F) (w : E × F) :
    fderiv ℝ (twoHoleTheoremMTensor ψ φ) z w =
      φ z.2 * fderiv ℝ ψ z.1 w.1 + ψ z.1 * fderiv ℝ φ z.2 w.2 := by
  let L : E × F →L[ℝ] E := ContinuousLinearMap.fst ℝ E F
  let R : E × F →L[ℝ] F := ContinuousLinearMap.snd ℝ E F
  have hL := ((hψ z.1).hasFDerivAt).comp z (L.hasFDerivAt (x := z))
  have hR := ((hφ z.2).hasFDerivAt).comp z (R.hasFDerivAt (x := z))
  change fderiv ℝ ((ψ ∘ Prod.fst) * (φ ∘ Prod.snd)) z w = _
  rw [(hL.mul hR).fderiv]
  simp [L, R, add_comm]

/-- The pure first-tag second derivative of a tensor test does not
differentiate its receiver cutoff. -/
theorem twoHoleTheoremMTensor_second_fst {ψ : E → ℝ} {φ : F → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hφ : ContDiff ℝ ∞ φ) (z : E × F) (e : E) :
    fderiv ℝ (fun z => fderiv ℝ (twoHoleTheoremMTensor ψ φ) z (e, 0)) z (e, 0) =
      (fderiv ℝ (fun X => fderiv ℝ ψ X e) z.1 e) * φ z.2 := by
  let δψ := fun X => fderiv ℝ ψ X e
  have hdψ : Differentiable ℝ δψ :=
    (((hψ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable (by simp))
  have hp : (fun z => fderiv ℝ (twoHoleTheoremMTensor ψ φ) z (e, 0)) =
      twoHoleTheoremMTensor δψ φ := by
    funext x
    rw [fderiv_tensor (hψ.differentiable (by simp)) (hφ.differentiable (by simp))]
    simp [twoHoleTheoremMTensor, δψ, mul_comm]
  rw [hp, fderiv_tensor hdψ (hφ.differentiable (by simp))]
  simp [δψ, mul_comm]

/-- The pure receiver second derivative of a tensor test does not
differentiate its first-tag cutoff. -/
theorem twoHoleTheoremMTensor_second_snd {ψ : E → ℝ} {φ : F → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hφ : ContDiff ℝ ∞ φ) (z : E × F) (e : F) :
    fderiv ℝ (fun z => fderiv ℝ (twoHoleTheoremMTensor ψ φ) z (0, e)) z (0, e) =
      ψ z.1 * (fderiv ℝ (fun y => fderiv ℝ φ y e) z.2 e) := by
  let δφ := fun y => fderiv ℝ φ y e
  have hdφ : Differentiable ℝ δφ :=
    (((hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable (by simp))
  have hp : (fun z => fderiv ℝ (twoHoleTheoremMTensor ψ φ) z (0, e)) =
      twoHoleTheoremMTensor ψ δφ := by
    funext x
    rw [fderiv_tensor (hψ.differentiable (by simp)) (hφ.differentiable (by simp))]
    simp [twoHoleTheoremMTensor, δφ]
  rw [hp, fderiv_tensor (hψ.differentiable (by simp)) hdφ]
  simp [δφ]

end ThermalCrystals.Ground
