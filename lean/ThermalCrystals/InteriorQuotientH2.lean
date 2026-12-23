module

public import ThermalCrystals.QuotientDivision
public import ThermalCrystals.FourierShiftedForm
public import ThermalCrystals.FreeElectrons

/-! Second derivatives of a function whose Bloch Laplacian is square integrable. -/

open MeasureTheory Filter Set Complex
open scoped ENNReal ComplexConjugate InnerProductSpace ContDiff
@[expose] public noncomputable section
namespace ThermalCrystals.Quotient

private theorem spectral_mass (F : Lp ℂ 2 μcell) :
    HasSum (fun n => ‖coeff F n‖^2) (‖F‖^2) := by
  convert parseval (Lp.memLp F) using 1
  rw [← Uniqueness.inner2_self_re (Lp.memLp F), SpectralLimit.inner2_coeLp,
    inner_self_eq_norm_sq_to_K]
  exact (Complex.ofReal_re _).symm.trans (congrArg Complex.re (Complex.ofReal_pow _ _))

private theorem momentum_component_le (L : Lattice) (κ : Fin 3 → ℝ) (n : Fin 3 → ℤ)
    (i : Fin 3) : (L.momentum κ n i)^2 ≤ 2 * L.kin κ n := by
  have h := Finset.single_le_sum (s := Finset.univ) (f := fun j => (L.momentum κ n j)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  unfold Lattice.kin
  linarith

/-- If `F = -(∇ + ik)² u` is in `L²`, then every component of `(∇ + ik) u` is in `H¹`. -/
theorem hessian_of_symbol (L : Lattice) (κ : Fin 3 → ℝ) {u : Cell → ℂ} (hu : MemH1 u)
    (F : Lp ℂ 2 μcell)
    (hF : ∀ n, coeff F n = ((2 * L.kin κ n : ℝ) : ℂ) * coeff u n) :
    ∀ i, MemH1 (covGrad L κ hu i) := by
  intro i
  have hs (n : Fin 3 → ℤ) : ‖coeff F n‖^2 = (2 * L.kin κ n)^2 * ‖coeff u n‖^2 := by
    rw [hF, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hdcoef (n : Fin 3 → ℤ) : ‖coeff (covGrad L κ hu i) n‖^2 =
      (L.momentum κ n i)^2 * ‖coeff u n‖^2 := by
    rw [coeff_covGrad, norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs]
  have hpair (j : Fin 3) (n : Fin 3 → ℤ) :
      (L.momentum κ n j)^2 * ‖coeff (covGrad L κ hu i) n‖^2 ≤ ‖coeff F n‖^2 := by
    rw [hdcoef, hs, ← mul_assoc, pow_two (2 * L.kin κ n)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (momentum_component_le L κ n j)
      (momentum_component_le L κ n i) (sq_nonneg _) ((sq_nonneg _).trans
      (momentum_component_le L κ n j))) (sq_nonneg _)
  have hadd (n : Fin 3 → ℤ) : L.momentum κ n = L.momentum 0 n + L.momentum κ 0 := by
    have he : (fun j : Fin 3 => (n j : ℝ) + κ j) = (fun j => (n j : ℝ)) + κ := rfl
    simp [Lattice.momentum, he, Matrix.mulVec_add, smul_add]
  apply memH1_of_summable_gradient_sq L (Lp.memLp _)
  intro j
  have hall := ((spectral_mass F).summable.mul_left 2).add
    ((spectral_mass (covGrad L κ hu i)).summable.mul_left (2 * (L.momentum κ 0 j)^2))
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hall
  have ht := congrFun (hadd n) j
  change L.momentum κ n j = L.momentum 0 n j + L.momentum κ 0 j at ht
  have hdiff : (L.momentum 0 n j)^2 ≤ 2*(L.momentum κ n j)^2 + 2*(L.momentum κ 0 j)^2 := by
    rw [ht]
    nlinarith only [sq_nonneg (L.momentum 0 n j + 2 * L.momentum κ 0 j)]
  nlinarith only [mul_le_mul_of_nonneg_right hdiff (sq_nonneg ‖coeff (covGrad L κ hu i) n‖), hpair j n]

end ThermalCrystals.Quotient
