import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Normed.Algebra.Spectrum

/-!
# Form resolvent of a closed form bounded below by one

Let `q ≥ 1` be a closed form on a complex Hilbert
space `K`, let `Q` be its form domain with the inner product `q`, and let `ι : Q →L[ℂ] K` be
the inclusion. Then `ι` is a contraction, it is injective and it has dense range. The operator
`G = ι ∘L ι†` on `K` is the inverse of the operator of the form: `ι† h` is the element of `Q`
with `q[ι† h, x] = ⟨h, ι x⟩` for every `x : Q`.

This file proves the properties of `G` that the functional calculus of the frozen operator
uses. They are stated for an arbitrary continuous linear map `ι` between complex Hilbert
spaces, and each theorem names the hypothesis on `ι` it needs.

* `formResolvent ι` is `ι ∘L ι†`.
* `formResolvent_weak`: `⟪ι† h, x⟫ = ⟪h, ι x⟫`.
* `isSelfAdjoint_formResolvent` and `formResolvent_nonneg`: `G` is self-adjoint and `0 ≤ G`.
* `norm_formResolvent_le`: `‖G‖ ≤ 1` if `‖ι‖ ≤ 1`.
* `spectrum_formResolvent_subset`: the real spectrum of `G` lies in `[0, 1]` if `‖ι‖ ≤ 1`.

Conventions. `inner ℂ x y` is conjugate-linear in `x` and linear in `y`. The order on
`K →L[ℂ] K` is the Loewner order of Mathlib: `f ≤ g` means that `g - f` is a positive operator
(`ContinuousLinearMap.le_def`). `spectrum ℝ` uses the real algebra structure `r ↦ r • 1` on
`K →L[ℂ] K`, so a real `r` lies in `spectrum ℝ T` exactly when `(r : ℂ)` lies in
`spectrum ℂ T` (`spectrum.algebraMap_mem_iff`).
-/

noncomputable section

namespace ThermalCrystals.Ground

variable {Q K : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The form resolvent `ι ∘L ι†` of a continuous linear map `ι : Q →L[ℂ] K` between complex
Hilbert spaces. When `Q` is the form domain of a closed form `q ≥ 1` on `K`, with inner
product `q`, and `ι` is the inclusion, this is the inverse of the operator of the form. -/
def formResolvent (ι : Q →L[ℂ] K) : K →L[ℂ] K := ι ∘L ContinuousLinearMap.adjoint ι

/-- The weak equation of the form resolvent: `⟪ι† h, x⟫ = ⟪h, ι x⟫` for `h : K` and `x : Q`.
With the inner product of `Q` read as the form `q`, this is `q[ι† h, x] = ⟨h, ι x⟩`. -/
theorem formResolvent_weak (ι : Q →L[ℂ] K) (h : K) (x : Q) :
    inner ℂ (ContinuousLinearMap.adjoint ι h) x = inner ℂ h (ι x) :=
  ContinuousLinearMap.adjoint_inner_left ι x h

/-- The form resolvent is self-adjoint. -/
theorem isSelfAdjoint_formResolvent (ι : Q →L[ℂ] K) : IsSelfAdjoint (formResolvent ι) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', formResolvent, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]

/-- The form resolvent is nonnegative in the Loewner order: it is a positive operator. -/
theorem formResolvent_nonneg (ι : Q →L[ℂ] K) : 0 ≤ formResolvent ι :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr (ContinuousLinearMap.isPositive_self_comp_adjoint ι)

/-- The form resolvent of a contraction is a contraction. -/
theorem norm_formResolvent_le (ι : Q →L[ℂ] K) (hι : ‖ι‖ ≤ 1) : ‖formResolvent ι‖ ≤ 1 :=
  calc ‖formResolvent ι‖ ≤ ‖ι‖ * ‖ContinuousLinearMap.adjoint ι‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖ι‖ * ‖ι‖ := by rw [LinearIsometryEquiv.norm_map]
    _ ≤ 1 * 1 := mul_le_mul hι hι (norm_nonneg _) zero_le_one
    _ = 1 := mul_one 1

/-- The real spectrum of the form resolvent of a contraction lies in `[0, 1]`. The lower bound
holds because the operator is nonnegative, the upper bound because its norm is at most `1`. -/
theorem spectrum_formResolvent_subset (ι : Q →L[ℂ] K) (hι : ‖ι‖ ≤ 1) :
    spectrum ℝ (formResolvent ι) ⊆ Set.Icc 0 1 := by
  intro x hx
  refine ⟨spectrum_nonneg_of_nonneg (formResolvent_nonneg ι) hx, ?_⟩
  calc x ≤ ‖x‖ := Real.le_norm_self x
    _ ≤ ‖formResolvent ι‖ * ‖(1 : K →L[ℂ] K)‖ := spectrum.norm_le_norm_mul_of_mem hx
    _ ≤ 1 * 1 := mul_le_mul (norm_formResolvent_le ι hι) ContinuousLinearMap.norm_id_le
        (norm_nonneg _) zero_le_one
    _ = 1 := mul_one 1

end ThermalCrystals.Ground
