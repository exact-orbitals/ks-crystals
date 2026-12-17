import ThermalCrystals.InteriorOrbitalLaplacian
import ThermalCrystals.InteriorQuotientH2

/-! Physical orbital estimates on the same finite-grid inverse at the L² endpoint. -/
noncomputable section
open MeasureTheory Filter Complex
open scoped ENNReal ComplexConjugate InnerProductSpace
namespace ThermalCrystals.Interior
open ThermalCrystals.Quotient GridMinimizer

private lemma coeff_mass {u : Cell → ℂ} (hu : MemLp u 2 μcell) :
    HasSum (fun n => ‖coeff u n‖^2) (‖cellToLp hu‖^2) := by
  convert parseval hu using 1
  rw [← Uniqueness.inner2_self_re hu, ← Uniqueness.raw_inner_toLp hu hu, inner_self_eq_norm_sq_to_K]
  simp [cellToLp, ← Complex.ofReal_pow]

/-- The critical physical first derivative estimate is uniform in reduced momentum.
F is the negative physical Bloch Laplacian and no potential appears in the constant. -/
theorem gradient_six_of_laplacian (L : Lattice) {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ)
    {u : Cell → ℂ} (hu : MemH1 u) (F : Lp ℂ 2 μcell)
    (hf : ∀ n, coeff F n = ((2*L.kin κ n : ℝ) : ℂ)*coeff u n) (i : Fin 3) :
    MemLp (covGrad L κ hu i) 6 μcell ∧
    lpNorm (covGrad L κ hu i) 6 μcell ≤ fourier_h1_lpNorm_six.choose *
      Real.sqrt ((7+(kinCoercConst L)⁻¹)*(‖cellToLp hu.1‖^2+‖F‖^2)) := by
  obtain ⟨hd,_⟩ := hessian_of_symbol L κ hu F hf i
  obtain ⟨h6,hS⟩ := fourier_h1_lpNorm_six.choose_spec.2 _ hd
  refine ⟨h6,hS.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) fourier_h1_lpNorm_six.choose_spec.1.le)⟩
  let c := kinCoercConst L
  have hc : 0 < c := kinCoercConst_pos L
  have hC : 0 ≤ 7+c⁻¹ := by positivity
  have hs := ((coeff_mass hu.1).add (coeff_mass (Lp.memLp F))).mul_left (7+c⁻¹)
  have heq : cellToLp (Lp.memLp F) = F := Lp.toLp_coeFn F _
  rw [heq] at hs
  apply le_trans (hd.2.tsum_le_tsum (g := fun n => (7+c⁻¹)*(‖coeff u n‖^2+‖coeff F n‖^2)) _ hs.summable) hs.tsum_eq.le
  intro n
  let k := L.kin κ n
  have hk : 0 ≤ k := kin_nonneg L κ n
  have hweight : (1+∑ j, (n j : ℝ)^2) ≤ 7 + c⁻¹*k := by
    apply (mul_le_mul_iff_right₀ hc).mp
    have h := kin_ge_of_mem_BZ L hκ n
    change c*(∑ j, (n j : ℝ)^2) - 6*c ≤ k at h
    rw [mul_add,mul_add, ← mul_assoc c, mul_inv_cancel₀ hc.ne', one_mul]
    linarith
  have hi : (L.momentum κ n i)^2 ≤ 2*k := by
    have hh := Finset.single_le_sum (s := Finset.univ) (f := fun j => (L.momentum κ n j)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    dsimp [k,Lattice.kin]
    linarith
  have hscale : (1+∑ j, (n j : ℝ)^2)*(L.momentum κ n i)^2 ≤ (7+c⁻¹)*(1+(2*k)^2) := by
    refine (mul_le_mul hweight hi (sq_nonneg _) (by positivity)).trans ?_
    have h1 : 2*k ≤ 1+(2*k)^2 := by nlinarith [sq_nonneg (2*k-1)]
    have h2 : k*(2*k) ≤ 1+(2*k)^2 := by nlinarith [sq_nonneg k]
    nlinarith only [mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 7),
      mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hc.le)]
  rw [coeff_covGrad, hf, norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  change _ ≤ (7+c⁻¹)*(_ + (2*k)^2*_)
  nlinarith only [mul_le_mul_of_nonneg_right hscale (sq_nonneg ‖coeff u n‖)]

end ThermalCrystals.Interior
