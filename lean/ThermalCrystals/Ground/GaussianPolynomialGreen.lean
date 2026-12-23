module

public import ThermalCrystals.Ground.GaussianWeakGreen
public import ThermalCrystals.Ground.GaussianDegreeSpaces

/-!
# The Gaussian Dirichlet form of polynomials

The Dirichlet pairing, the symmetry of the generator, and its eigenvalue on the orthogonal
difference of consecutive degree spaces.
-/

@[expose] public noncomputable section

open MeasureTheory MvPolynomial InnerProductSpace RealAnalysis.WeakGradient
open scoped ContDiff InnerProductSpace ENNReal

namespace ThermalCrystals.Ground

private theorem gradient_peval_continuous (p : Poly3) : Continuous (gradient (peval p)) :=
  (toDual ℝ Phys).symm.continuous.comp
    ((contDiff_peval p).continuous_fderiv (by simp))

/-- The coordinates of the gradient of a polynomial are the evaluated partial derivatives. -/
theorem gaussianPolynomial_gradient_coordinate (p : Poly3) (x : Phys) (i : Fin 3) :
    gradient (peval p) x i = peval (pderiv i p) x := by
  let e : Phys := EuclideanSpace.single i 1
  calc
    _ = ⟪gradient (peval p) x, e⟫_ℝ := by
      change gradient (peval p) x i = ⟪gradient (peval p) x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ
      rw [EuclideanSpace.inner_single_right, conj_trivial, one_mul]
    _ = fderiv ℝ (peval p) x e := inner_gradient_left
    _ = _ := by rw [fderiv_peval_apply]; simp [e]

theorem gaussianPolynomial_gradient_memLp (p : Poly3) :
    MemLp (gradient (peval p)) 2 degreeGaussianMeasure := by
  apply (memLp_two_iff_integrable_sq_norm (gradient_peval_continuous p).aestronglyMeasurable).2
  have h (i : Fin 3) : Integrable (fun x : Phys => peval (pderiv i p) x ^ 2)
      degreeGaussianMeasure := by
    have hi : MemLp (peval (pderiv i p)) 2 degreeGaussianMeasure :=
      gaussianPolynomial_memLp (pderiv i p)
    exact hi.integrable_sq
  refine (integrable_finsetSum Finset.univ (fun i _ => h i)).congr (ae_of_all _ fun x => ?_)
  simp only [EuclideanSpace.norm_sq_eq, gaussianPolynomial_gradient_coordinate,
    Real.norm_eq_abs, sq_abs]

private theorem gaussianPolynomial_inner_eval (p q : Poly3) :
    ⟪gaussianPolynomialLinear p, gaussianPolynomialLinear q⟫_ℝ =
      ∫ x : Phys, peval p x * peval q x ∂degreeGaussianMeasure := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [gaussianPolynomialVector_coe p, gaussianPolynomialVector_coe q] with x hp hq
  change ⟪gaussianPolynomialVector p x, gaussianPolynomialVector q x⟫_ℝ =
    peval p x * peval q x
  rw [hp, hq]
  simp [RCLike.inner_apply, mul_comm, peval]

/-- The pairing of `p` with the generator of `q` is the Gaussian integral of `∇p ⋅ ∇q`. -/
theorem gaussianPolynomial_dirichletPairing (p q : Poly3) :
    ⟪gaussianPolynomialLinear p, gaussianPolynomialLinear (gaussianPolynomialGenerator q)⟫_ℝ =
      ∫ x : Phys, ∑ i : Fin 3, peval (pderiv i p) x * peval (pderiv i q) x
        ∂degreeGaussianMeasure := by
  have hp : MemLp (peval p) 2 degreeGaussianMeasure := gaussianPolynomial_memLp p
  have hweak : HasWeakGradient (peval p) (gradient (peval p)) :=
    classical_hasWeakGradient (contDiff_peval p)
  have h := (gaussianWeakGreen hweak
    (continuous_peval p).locallyIntegrable (gradient_peval_continuous p).locallyIntegrable
    hp (gaussianPolynomial_gradient_memLp p) q).2.2
  rw [gaussianPolynomial_inner_eval]
  exact h.trans (integral_congr_ae (ae_of_all _ fun x => by
    simp only [gaussianPolynomial_gradient_coordinate]))

theorem gaussianPolynomial_generator_symmetric (p q : Poly3) :
    ⟪gaussianPolynomialLinear p, gaussianPolynomialLinear (gaussianPolynomialGenerator q)⟫_ℝ =
      ⟪gaussianPolynomialLinear (gaussianPolynomialGenerator p), gaussianPolynomialLinear q⟫_ℝ := by
  rw [real_inner_comm (gaussianPolynomialLinear q)
      (gaussianPolynomialLinear (gaussianPolynomialGenerator p)),
    gaussianPolynomial_dirichletPairing, gaussianPolynomial_dirichletPairing]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- A polynomial of degree at most `m + 1` orthogonal to degree at most `m` is an eigenvector of the
generator with eigenvalue `m + 1`. -/
theorem gaussianPolynomial_generator_on_degreeBlock {q : Poly3} {m : ℕ}
    (hq : q ∈ restrictTotalDegree (Fin 3) ℝ (m + 1))
    (horth : gaussianPolynomialLinear q ∈ (gaussianDegreeSpace m)ᗮ) :
    gaussianPolynomialLinear (gaussianPolynomialGenerator q) =
      ((m + 1 : ℕ) : ℝ) • gaussianPolynomialLinear q := by
  let P := gaussianPolynomialLinear
  let c : ℝ := (m + 1 : ℕ)
  let W := gaussianDegreeSpace m
  let v := P (gaussianPolynomialGenerator q) - c • P q
  have hv : v ∈ W := gaussianDegreeSpace_generator_defect hq
  have ho : v ∈ Wᗮ := by
    apply (Submodule.mem_orthogonal W v).2
    intro u hu
    obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hu
    change ⟪P p, P (gaussianPolynomialGenerator q) - c • P q⟫_ℝ = 0
    rw [inner_sub_right, real_inner_smul_right,
      gaussianPolynomial_generator_symmetric p q,
      (Submodule.mem_orthogonal W (P q)).1 horth _ (gaussianDegreeSpace_generator_mem hp),
      (Submodule.mem_orthogonal W (P q)).1 horth _ (Submodule.mem_map.mpr ⟨p, hp, rfl⟩),
      mul_zero, sub_zero]
  have hz : ⟪v, v⟫_ℝ = 0 := (Submodule.mem_orthogonal W v).1 ho v hv
  have hv0 : v = 0 := (inner_self_eq_zero.mp hz)
  exact sub_eq_zero.mp hv0

end ThermalCrystals.Ground
