module

public import ThermalCrystals.Ground.GaussianCharacterUniqueness
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.MeasureTheory.Function.L2Space
public import ThermalCrystals.Ground.HarmonicPolynomial

/-!
# Polynomials are dense in Gaussian L²
-/

@[expose] public noncomputable section

open MeasureTheory MvPolynomial
open scoped InnerProductSpace ENNReal

namespace ThermalCrystals.Ground

/-- A polynomial as a vector of Gaussian `L²`. -/
def gaussianPolynomialVector (q : Poly3) : Lp ℝ 2 degreeGaussianMeasure :=
  (gaussianPolynomial_memLp q).toLp (fun x : Phys => eval (fun i => x i) q)

theorem gaussianPolynomialVector_coe (q : Poly3) :
    (gaussianPolynomialVector q : Phys → ℝ) =ᵐ[degreeGaussianMeasure]
      (fun x => eval (fun i => x i) q) :=
  (gaussianPolynomial_memLp q).coeFn_toLp

/-- The linear map from polynomials to Gaussian `L²`. -/
def gaussianPolynomialLinear : Poly3 →ₗ[ℝ] Lp ℝ 2 degreeGaussianMeasure where
  toFun := gaussianPolynomialVector
  map_add' p q := by
    apply Lp.ext
    filter_upwards [gaussianPolynomialVector_coe (p + q), gaussianPolynomialVector_coe p,
      gaussianPolynomialVector_coe q, Lp.coeFn_add (gaussianPolynomialVector p)
        (gaussianPolynomialVector q)] with x hpq hp hq hadd
    rw [hadd, hpq, Pi.add_apply, hp, hq, eval_add]
  map_smul' r q := by
    apply Lp.ext
    filter_upwards [gaussianPolynomialVector_coe (r • q), gaussianPolynomialVector_coe q,
      Lp.coeFn_smul r (gaussianPolynomialVector q)] with x hrq hq hsmul
    change gaussianPolynomialVector (r • q) x = (r • gaussianPolynomialVector q) x
    rw [hrq, hsmul, Pi.smul_apply, hq, smul_eval, smul_eq_mul]

private theorem gaussianPolynomialVector_inner (f : Lp ℝ 2 degreeGaussianMeasure) (q : Poly3) :
    ⟪f, gaussianPolynomialVector q⟫_ℝ =
      ∫ x : Phys, f x * eval (fun i => x i) q ∂degreeGaussianMeasure := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ((gaussianPolynomialVector_coe q).mono fun x hx => ?_)
  change ⟪f x, gaussianPolynomialVector q x⟫_ℝ = f x * eval (fun i => x i) q
  rw [hx]
  simp [RCLike.inner_apply, mul_comm]

/-- The polynomials are dense in real Gaussian `L²`. -/
theorem gaussianPolynomialLinear_dense : Dense
    (((LinearMap.range gaussianPolynomialLinear) : Submodule ℝ (Lp ℝ 2 degreeGaussianMeasure)) :
      Set (Lp ℝ 2 degreeGaussianMeasure)) := by
  let S := LinearMap.range gaussianPolynomialLinear
  have hz : S.topologicalClosureᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro u hu
    rw [Submodule.mem_bot]
    apply Lp.ext
    have hhq (q : Poly3) :
        (∫ x : Phys, u x * eval (fun i => x i) q ∂degreeGaussianMeasure) = 0 := by
      have hq : gaussianPolynomialVector q ∈ S := ⟨q, rfl⟩
      have hzero := (Submodule.mem_orthogonal' S.topologicalClosure u).1 hu _
          (S.le_topologicalClosure hq)
      exact (gaussianPolynomialVector_inner u q).symm.trans hzero
    exact (gaussianPolynomial_orthogonal_ae_zero (Lp.memLp u) hhq).trans
      (Lp.coeFn_zero ℝ 2 degreeGaussianMeasure).symm
  let : CompleteSpace S.topologicalClosure := S.isClosed_topologicalClosure.completeSpace_coe
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr (Submodule.orthogonal_eq_bot_iff.mp hz)

end ThermalCrystals.Ground
