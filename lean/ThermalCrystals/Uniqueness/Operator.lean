module

public import ThermalCrystals.FermiDirac
public import ThermalCrystals.Uniqueness.Overlap

/-! Operators given by summable occupations of a Hilbert basis. -/

open MeasureTheory Filter Set Topology InnerProductSpace
open scoped ENNReal InnerProductSpace
@[expose] public noncomputable section
namespace ThermalCrystals.Uniqueness
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The series of projections onto the basis vectors, weighted by summable occupations, converges
in norm. -/
theorem occupationOperator_summable {ι : Type*} (b : HilbertBasis ι ℂ H)
    (a : ι → ℝ) (hs : Summable a) :
    Summable (fun i => (a i : ℂ) • rankOne ℂ (b i) (b i)) := by
  apply Summable.of_norm
  convert hs.norm using 1
  funext i
  change ‖(a i : ℂ) • (rankOne ℂ (b i) (b i) : H →L[ℂ] H)‖ = ‖a i‖
  rw [norm_smul, norm_rankOne, b.orthonormal.norm_eq_one, mul_one, mul_one, Complex.norm_real]

/-- The operator with eigenvectors `b i` and summable eigenvalues `a i`. -/
def occupationOperator {ι : Type*} (b : HilbertBasis ι ℂ H) (a : ι → ℝ)
    (_hs : Summable a) : H →L[ℂ] H :=
  ∑' i, (a i : ℂ) • rankOne ℂ (b i) (b i)

theorem occupationOperator_apply {ι : Type*} (b : HilbertBasis ι ℂ H)
    (a : ι → ℝ) (hs : Summable a) (x : H) :
    occupationOperator b a hs x = ∑' i, (a i : ℂ) • (inner ℂ (b i) x • b i) := by
  exact (ContinuousLinearMap.apply ℂ H x).map_tsum (occupationOperator_summable b a hs)

theorem occupationOperator_basis {ι : Type*} (b : HilbertBasis ι ℂ H)
    (a : ι → ℝ) (hs : Summable a) (j : ι) :
    occupationOperator b a hs (b j) = (a j : ℂ) • b j := by
  classical
  rw [occupationOperator_apply]
  have heq : (fun i => (a i : ℂ) • (inner ℂ (b i) (b j) • b i)) =
      fun i => if i = j then (a j : ℂ) • b j else 0 := by
    funext i
    rw [orthonormal_iff_ite.mp b.orthonormal i j]
    split_ifs with h
    · subst i; simp
    · simp
  rw [heq, tsum_ite_eq]

/-- The coefficients of the image of a vector under this operator. -/
theorem occupationOperator_coeff {ι : Type*} (b : HilbertBasis ι ℂ H)
    (a : ι → ℝ) (hs : Summable a) (x : H) (i : ι) :
    inner ℂ (b i) (occupationOperator b a hs x) = (a i : ℂ) * inner ℂ (b i) x := by
  classical
  have hsum : Summable (fun j => (a j : ℂ) • (inner ℂ (b j) x • b j)) :=
    ((occupationOperator_summable b a hs).hasSum.mapL (ContinuousLinearMap.apply ℂ H x)).summable
  rw [occupationOperator_apply]
  change (innerSL ℂ (b i)) (∑' j, (a j : ℂ) • (inner ℂ (b j) x • b j)) = _
  rw [(innerSL ℂ (b i)).map_tsum hsum]
  change (∑' j, inner ℂ (b i) ((a j : ℂ) • (inner ℂ (b j) x • b j))) = _
  have hterm (j : ι) : inner ℂ (b i) ((a j : ℂ) • (inner ℂ (b j) x • b j)) =
      if j = i then (a i : ℂ) * inner ℂ (b i) x else 0 := by
    rw [inner_smul_right, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal i j]
    by_cases h : j = i
    · subst j; simp
    · simp [h, Ne.symm h]
  simp_rw [hterm]
  rw [tsum_ite_eq]
/-- Two such operators agree if and only if the eigenvalues agree for each pair of basis vectors
that are not orthogonal. -/
theorem occupationOperator_eq_iff {ι η : Type*} (b : HilbertBasis ι ℂ H)
    (c : HilbertBasis η ℂ H) (f : ι → ℝ) (a : η → ℝ)
    (hf : Summable f) (ha : Summable a) :
    occupationOperator b f hf = occupationOperator c a ha ↔
      ∀ i j, overlap b c i j ≠ 0 → f i = a j := by
  constructor
  · intro heq i j hP
    have hz : inner ℂ (b i) (c j) ≠ 0 := by
      intro hzero
      apply hP
      simp [overlap, hzero]
    have hh := congrArg (fun T : H →L[ℂ] H => inner ℂ (b i) (T (c j))) heq
    rw [occupationOperator_coeff, occupationOperator_basis, inner_smul_right] at hh
    exact_mod_cast (mul_right_cancel₀ hz hh)
  · intro hmatch
    have heig (j : η) : occupationOperator b f hf (c j) = (a j : ℂ) • c j := by
      apply b.repr.injective
      apply lp.ext
      funext i
      rw [b.repr_apply_apply, b.repr_apply_apply, occupationOperator_coeff, inner_smul_right]
      by_cases hz : inner ℂ (b i) (c j) = 0
      · simp [hz]
      · have hP : overlap b c i j ≠ 0 := by
          simpa only [overlap, ne_eq, sq_eq_zero_iff, norm_eq_zero] using hz
        rw [hmatch i j hP]
    apply ContinuousLinearMap.ext
    intro x
    have hsum := (c.hasSum_repr x).mapL (occupationOperator b f hf)
    have hsum' := (c.hasSum_repr x).mapL (occupationOperator c a ha)
    have hterms : (fun j => occupationOperator b f hf (c.repr x j • c j)) =
        fun j => occupationOperator c a ha (c.repr x j • c j) := by
      funext j
      rw [map_smul, map_smul, heig, occupationOperator_basis]
    rw [hterms] at hsum
    exact hsum.unique hsum'
end ThermalCrystals.Uniqueness
