module

public import ThermalCrystals.Ground.GaussianDegreeSpaces
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import ThermalCrystals.Defs

/-!
# An orthonormal basis of polynomials of bounded degree
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace ThermalCrystals.Ground


/-- An orthonormal basis of the polynomials of degree at most `p`. -/
def gaussianOrthonormalPolynomials (p : ℕ) :
    OrthonormalBasis (Fin (Module.finrank ℝ (gaussianDegreeSpace p))) ℝ (gaussianDegreeSpace p) :=
  stdOrthonormalBasis ℝ (gaussianDegreeSpace p)

/-- The squared Gaussian `L²` norm as an integral. -/
theorem gaussianL2_sq_integral {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : Phys → H} (hf : MemLp f 2 degreeGaussianMeasure) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂degreeGaussianMeasure := by
  rw [← @real_inner_self_eq_norm_sq (Lp H 2 degreeGaussianMeasure), MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  refine hf.coeFn_toLp.mono fun x hx => ?_
  change ⟪(hf.toLp f) x, (hf.toLp f) x⟫_ℝ = ‖f x‖ ^ 2
  rw [hx, real_inner_self_eq_norm_sq]

/-- The squared Gaussian `L²` norm as a nonnegative integral. -/
theorem gaussianL2_sq_lintegral {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : Phys → H} (hf : MemLp f 2 degreeGaussianMeasure) :
    ENNReal.ofReal (‖hf.toLp f‖ ^ 2) =
      ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂degreeGaussianMeasure := by
  rw [gaussianL2_sq_integral hf]
  exact ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf)
    (ae_of_all _ fun x => sq_nonneg ‖f x‖)

/-- The squared norm of the degree projection is the sum of the squared coefficients. -/
theorem gaussianDegreeProjection_sq_eq_sum {ι : Type*} [Fintype ι] {p : ℕ}
    (e : OrthonormalBasis ι ℝ (gaussianDegreeSpace p)) (f : GaussianL2) :
    ‖(gaussianDegreeSpace p).starProjection f‖ ^ 2 =
      ∑ i, (∫ x, (e i : GaussianL2) x * f x ∂degreeGaussianMeasure) ^ 2 := by
  let U := gaussianDegreeSpace p
  let y := U.orthogonalProjectionOnto f
  change ‖(y : GaussianL2)‖ ^ 2 = _
  calc
    _ = ∑ i, ⟪e i, y⟫_ℝ ^ 2 := (e.sum_sq_inner_right y).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
      simp only [MeasureTheory.L2.inner_def, RCLike.inner_apply, conj_trivial, mul_comm]

end ThermalCrystals.Ground
