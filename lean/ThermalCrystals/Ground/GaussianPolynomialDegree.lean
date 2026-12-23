module

public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Tactic.Abel

/-!
# The Gaussian generator and the degree

On polynomials the nonnegative Gaussian generator is `-Δ + x ⋅ ∇`. At degree `n + 1` it is
multiplication by `n + 1` up to lower degree.
-/

@[expose] public noncomputable section

open MvPolynomial

namespace ThermalCrystals.Ground

variable {ι : Type*} [Fintype ι]

/-- The algebraic Ornstein–Uhlenbeck generator `-Δ + x ⋅ ∇`. -/
def gaussianPolynomialGenerator : MvPolynomial ι ℝ →ₗ[ℝ] MvPolynomial ι ℝ :=
  (∑ i : ι, (LinearMap.mulLeft ℝ (X i)).comp (pderiv i).toLinearMap) -
    ∑ i : ι, (pderiv i).toLinearMap.comp (pderiv i).toLinearMap

theorem gaussianPolynomialGenerator_apply (q : MvPolynomial ι ℝ) :
    gaussianPolynomialGenerator q =
      (∑ i : ι, X i * pderiv i q) - ∑ i : ι, pderiv i (pderiv i q) := by
  simp [gaussianPolynomialGenerator, LinearMap.sum_apply]

/-- By Euler's identity the generator acts on a homogeneous polynomial of degree `d` as `d`, up to
the Laplacian, which has degree `d - 2`. -/
theorem gaussianPolynomialGenerator_homogeneous_defect {q : MvPolynomial ι ℝ}
    {d : ℕ} (hq : q.IsHomogeneous d) :
    (gaussianPolynomialGenerator q - (d : ℝ) • q).IsHomogeneous (d - 2) := by
  have hEuler : ∑ i : ι, X i * pderiv i q = (d : ℝ) • q := by
    rw [Nat.cast_smul_eq_nsmul]
    exact hq.sum_X_mul_pderiv
  have hlap : (∑ i : ι, pderiv i (pderiv i q)).IsHomogeneous (d - 2) := by
    refine IsHomogeneous.sum _ _ _ fun i _ => ?_
    have hi := (hq.pderiv (i := i)).pderiv (i := i)
    rwa [Nat.sub_sub] at hi
  have heq : gaussianPolynomialGenerator q - (d : ℝ) • q =
      - ∑ i : ι, pderiv i (pderiv i q) := by
    rw [gaussianPolynomialGenerator_apply, hEuler]
    abel
  rw [heq]
  exact hlap.neg

private theorem gaussianPolynomialGenerator_mem_of_homogeneous {q : MvPolynomial ι ℝ}
    {d n : ℕ} (hq : q.IsHomogeneous d) (hd : d ≤ n) :
    gaussianPolynomialGenerator q ∈ restrictTotalDegree ι ℝ n := by
  have hq₁ : q ∈ restrictTotalDegree ι ℝ n :=
    (mem_restrictTotalDegree _ _ _).2 (hq.totalDegree_le.trans hd)
  have hq₂ : gaussianPolynomialGenerator q - (d : ℝ) • q ∈ restrictTotalDegree ι ℝ n :=
    (mem_restrictTotalDegree _ _ _).2
      ((gaussianPolynomialGenerator_homogeneous_defect hq).totalDegree_le.trans
        ((Nat.sub_le _ _).trans hd))
  have h := (restrictTotalDegree ι ℝ n).add_mem hq₂
    ((restrictTotalDegree ι ℝ n).smul_mem (d : ℝ) hq₁)
  simpa only [sub_add_cancel] using h

theorem gaussianPolynomialGenerator_mem {q : MvPolynomial ι ℝ} {n : ℕ}
    (hq : q ∈ restrictTotalDegree ι ℝ n) :
    gaussianPolynomialGenerator q ∈ restrictTotalDegree ι ℝ n := by
  have hdeg := (mem_restrictTotalDegree _ _ _).1 hq
  rw [← sum_homogeneousComponent (φ := q), map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  exact gaussianPolynomialGenerator_mem_of_homogeneous (homogeneousComponent_isHomogeneous d q)
    (Nat.le_trans (Nat.le_of_lt_succ (Finset.mem_range.1 hd)) hdeg)

/-- On degree at most `n + 1`, the generator minus `n + 1` has degree at most `n`. -/
theorem gaussianPolynomialGenerator_top_defect {q : MvPolynomial ι ℝ} {n : ℕ}
    (hq : q ∈ restrictTotalDegree ι ℝ (n + 1)) :
    gaussianPolynomialGenerator q - ((n + 1 : ℕ) : ℝ) • q ∈ restrictTotalDegree ι ℝ n := by
  have hdeg := (mem_restrictTotalDegree _ _ _).1 hq
  rw [← sum_homogeneousComponent (φ := q), map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hdn : d ≤ n + 1 := (Nat.le_of_lt_succ (Finset.mem_range.1 hd)).trans hdeg
  by_cases h : d = n + 1
  · subst d
    exact (mem_restrictTotalDegree _ _ _).2
      ((gaussianPolynomialGenerator_homogeneous_defect
        (homogeneousComponent_isHomogeneous (n := n + 1) (φ := q))).totalDegree_le.trans
          (by omega))
  · have hdn' : d ≤ n := by omega
    have hhom := homogeneousComponent_isHomogeneous (n := d) (φ := q)
    have hmem := (mem_restrictTotalDegree _ _ _).2 (hhom.totalDegree_le.trans hdn')
    exact (restrictTotalDegree ι ℝ n).sub_mem
      (gaussianPolynomialGenerator_mem_of_homogeneous hhom hdn')
      ((restrictTotalDegree ι ℝ n).smul_mem (((n + 1 : ℕ) : ℝ)) hmem)

end ThermalCrystals.Ground
