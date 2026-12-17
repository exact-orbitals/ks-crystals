import ThermalCrystals.Ground.HarmonicGrowthVector

noncomputable section
namespace ThermalCrystals.Ground.HarmonicTangent

open Set InnerProductSpace
open scoped ContDiff BigOperators

def complexDiagonalPolynomial {n j : ℕ} (A : HarmonicGrowth.Space n [×j]→L[ℝ] ℂ) :
    MvPolynomial (Fin n) ℂ :=
  ∑ t : Fin j → Fin n, MvPolynomial.C (A (fun i => EuclideanSpace.basisFun (Fin n) ℝ (t i))) *
    ∏ i : Fin j, MvPolynomial.X (t i)

lemma complexDiagonalPolynomial_totalDegree {n j : ℕ}
    (A : HarmonicGrowth.Space n [×j]→L[ℝ] ℂ) :
    (complexDiagonalPolynomial A).totalDegree ≤ j := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro t _
  apply (MvPolynomial.totalDegree_mul _ _).trans
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact (MvPolynomial.totalDegree_finsetProd _ _).trans (by simp [MvPolynomial.totalDegree_X])

lemma eval_complexDiagonalPolynomial {n j : ℕ} (A : HarmonicGrowth.Space n [×j]→L[ℝ] ℂ)
    (x : HarmonicGrowth.Space n) :
    MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) (complexDiagonalPolynomial A) = A (fun _ => x) := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have expand : (∑ i : Fin n, x i • e i) = x := e.sum_repr x
  have multilinear := A.toMultilinearMap.map_sum (fun (_ : Fin j) (i : Fin n) => x i • e i)
  change A (fun _ : Fin j => ∑ i : Fin n, x i • e i) =
    ∑ t : Fin j → Fin n, A (fun k => x (t k) • e (t k)) at multilinear
  rw [expand] at multilinear
  rw [multilinear]
  simp only [complexDiagonalPolynomial, map_sum, map_mul, MvPolynomial.eval_C, map_prod,
    MvPolynomial.eval_X]
  apply Finset.sum_congr rfl
  intro t _
  rw [A.map_smul_univ]
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  norm_cast
  dsimp [e]
  simp [smul_eq_mul, mul_comm]

def complexTaylorPolynomial {n : ℕ} (u : HarmonicGrowth.Space n → ℂ) (d : ℕ) :
    MvPolynomial (Fin n) ℂ :=
  ∑ j ∈ Finset.range (d + 1),
    MvPolynomial.C (((j.factorial : ℝ)⁻¹ : ℂ)) *
      complexDiagonalPolynomial (iteratedFDeriv ℝ j u 0)

lemma complexTaylorPolynomial_totalDegree {n : ℕ} (u : HarmonicGrowth.Space n → ℂ) (d : ℕ) :
    (complexTaylorPolynomial u d).totalDegree ≤ d := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro j hj
  apply (MvPolynomial.totalDegree_mul _ _).trans
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact (complexDiagonalPolynomial_totalDegree _).trans
    (Nat.le_of_lt_succ (Finset.mem_range.mp hj))

lemma eval_complexTaylorPolynomial {n d : ℕ} {u : HarmonicGrowth.Space n → ℂ}
    (harm : HarmonicOnNhd u Set.univ) {C : ℝ}
    (grow : ∀ x, ‖u x‖ ≤ C * (1 + ‖x‖) ^ d) (x : HarmonicGrowth.Space n) :
    u x = MvPolynomial.eval (fun i => ((x i : ℝ) : ℂ)) (complexTaylorPolynomial u d) := by
  rw [HarmonicGrowth.harmonic_growth_vector_finiteTaylor harm grow x]
  simp only [complexTaylorPolynomial, map_sum, map_mul, MvPolynomial.eval_C,
    eval_complexDiagonalPolynomial]
  apply Finset.sum_congr rfl
  intro j _
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul]
  norm_cast

end ThermalCrystals.Ground.HarmonicTangent
