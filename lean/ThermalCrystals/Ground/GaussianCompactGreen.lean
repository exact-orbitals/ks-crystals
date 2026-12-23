module

public import Common.WeakGradient
public import ThermalCrystals.Ground.HarmonicPolynomial
public import ThermalCrystals.Ground.GaussianPolynomialMoments

/-!
# The Gaussian Green identity with a cutoff

The weak gradient is tested with a smooth cutoff times the unit Gaussian times a polynomial. The
derivative of the cutoff gives an explicit error term.
-/

@[expose] public noncomputable section

open MeasureTheory MvPolynomial RealAnalysis.WeakGradient
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground

/-- The unit Gaussian `e^(-|x|²/2)`. -/
def gaussianUnitWeight (x : Phys) : ℝ := Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2)

private theorem gaussianUnitWeight_smooth : ContDiff ℝ ∞ gaussianUnitWeight := by
  have h : ContDiff ℝ ∞ (fun x : Phys => ‖x‖ ^ 2) := contDiff_norm_sq ℝ
  exact Real.contDiff_exp.comp (contDiff_const.mul h)

private theorem gaussianUnitWeight_fderiv_single (x : Phys) (i : Fin 3) :
    fderiv ℝ gaussianUnitWeight x (EuclideanSpace.single i 1) =
      -x i * gaussianUnitWeight x := by
  have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (-(1 / 2 : ℝ))).exp
  change HasFDerivAt gaussianUnitWeight _ x at h
  rw [h.fderiv]
  simp [gaussianUnitWeight, EuclideanSpace.inner_single_right, smul_eq_mul]; ring

/-- The weak gradient tested in direction `i` with `χ k₁ p`, where `k₁` is the unit Gaussian. For `p
= ∂ᵢ q`, the sum over the three directions is the truncated Green pairing with `-Δ + x ⋅ ∇`. -/
theorem gaussianCompactGreen_direction
    {f : Phys → ℝ} {df : Phys → Phys} (hweak : HasWeakGradient f df)
    (hfloc : LocallyIntegrable f (volume : Measure Phys))
    (hdloc : LocallyIntegrable df (volume : Measure Phys))
    {χ : Phys → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (p : Poly3) (i : Fin 3) :
    let e : Phys := EuclideanSpace.single i 1
    let A : Phys → ℝ := fun x => f x *
      (gaussianUnitWeight x * χ x * (x i * peval p x - peval (pderiv i p) x) -
        gaussianUnitWeight x * fderiv ℝ χ x e * peval p x)
    let B : Phys → ℝ := fun x => df x i * (gaussianUnitWeight x * χ x * peval p x)
    Integrable A ∧ Integrable B ∧ (∫ x, A x) = ∫ x, B x := by
  let e : Phys := EuclideanSpace.single i 1
  let A : Phys → ℝ := fun x => f x *
    (gaussianUnitWeight x * χ x * (x i * peval p x - peval (pderiv i p) x) -
      gaussianUnitWeight x * fderiv ℝ χ x e * peval p x)
  let B : Phys → ℝ := fun x => df x i * (gaussianUnitWeight x * χ x * peval p x)
  change Integrable A ∧ Integrable B ∧ (∫ x, A x) = ∫ x, B x
  let T : Phys → ℝ := (χ * gaussianUnitWeight) * peval p
  have hpS : ContDiff ℝ ∞ (peval p) := by
    change ContDiff ℝ ∞ (fun x : Phys => MvPolynomial.eval (fun i => x i) p)
    exact (gaussianPolynomial_hasTemperateGrowth p).1
  have hs : ContDiff ℝ ∞ T := (hχ.mul gaussianUnitWeight_smooth).mul hpS
  have hc : HasCompactSupport T := hχc.mul_right.mul_right
  have hχD : Differentiable ℝ χ := hχ.differentiable (by simp)
  have hwD : Differentiable ℝ gaussianUnitWeight := gaussianUnitWeight_smooth.differentiable
      (by simp)
  have hpD := differentiable_peval p
  have hleft : (fun x => f x * fderiv ℝ T x e) = fun x => -A x := by
    funext x
    unfold T
    rw [fderiv_mul ((hχD.mul hwD).differentiableAt) (hpD.differentiableAt)]
    simp only [Pi.mul_apply, add_apply, smul_apply,
      smul_eq_mul]
    rw [fderiv_mul hχD.differentiableAt hwD.differentiableAt]
    simp only [add_apply, smul_apply, smul_eq_mul]
    have hp : fderiv ℝ (peval p) x e = peval (pderiv i p) x := by
      rw [fderiv_peval_apply]
      simp [e]
    rw [hp, gaussianUnitWeight_fderiv_single]
    unfold A
    ring
  have hright : (fun x => ⟪df x, e⟫_ℝ * T x) = B := by
    funext x
    have hi : ⟪df x, e⟫_ℝ = df x i := by simp [e, EuclideanSpace.inner_single_right]
    rw [hi]
    unfold T B
    simp only [Pi.mul_apply]
    ring
  have hA := integrable_test_direction hfloc hs hc e
  have hB := integrable_gradient_test hdloc hs.continuous hc e
  have hpair := hweak T hs hc e
  rw [hleft] at hA hpair
  rw [hright] at hB hpair
  rw [integral_neg] at hpair
  have hAn := hA.neg
  have hcancel : -(fun x => -A x) = A := by funext x; simp
  rw [hcancel] at hAn
  exact ⟨hAn, hB, neg_injective hpair⟩

end ThermalCrystals.Ground
