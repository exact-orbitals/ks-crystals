import ThermalCrystals.GridNuclearDensity
import ThermalCrystals.OperatorLayerEntropy
import Mathlib.Analysis.Convex.Jensen

/-! # Scalar Jensen transfer to the trace entropy of a spectral mixture -/
open MeasureTheory Filter Set Topology Complex InnerProductSpace
open scoped ENNReal InnerProductSpace
noncomputable section
namespace ThermalCrystals.GridMinimizer
open DensityMatrix OperatorLayerEntropy

/-- Countable subprobability Jensen, with the missing weight at occupation zero.
All series used in the real-valued inequality are explicitly summable. -/
theorem fdEntropy_subprobability {ι : Type*} (w x : ι → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hx : ∀ i, x i ∈ Icc (0 : ℝ) 2)
    (hws : Summable w) (hw1 : (∑' i, w i) ≤ 1)
    (hxs : Summable (fun i => w i * x i))
    (hes : Summable (fun i => w i * fdEntropy (x i))) :
    (∑' i, w i * fdEntropy (x i)) ≤ fdEntropy (∑' i, w i * x i) := by
  have hz : fdEntropy 0 = 0 := by simp [fdEntropy, Real.negMulLog]
  have hfinite (s : Finset ι) : (∑ i ∈ s, w i * fdEntropy (x i)) ≤
      fdEntropy (∑ i ∈ s, w i * x i) := by
    have hm : (∑ i ∈ s, w i) ≤ 1 :=
      (hws.sum_le_tsum s (fun i _ => hw0 i)).trans hw1
    have h := strictConcaveOn_fdEntropy.concaveOn.map_add_sum_le
      (t := s) (w := w) (p := x) (v := 1 - ∑ i ∈ s, w i) (q := 0)
      (fun i _ => hw0 i) (by ring) (fun i _ => hx i) (sub_nonneg.mpr hm) (by norm_num)
    simpa only [smul_eq_mul, hz, mul_zero, zero_add] using h
  have hc := continuous_fdEntropy.continuousAt.tendsto.comp hxs.hasSum
  exact le_of_tendsto_of_tendsto hes.hasSum hc (Eventually.of_forall hfinite)

/-- Peierls' scalar diagonal inequality, derived here from countable Jensen and Bessel.
It applies even when the recorded orthonormal family omits part of the kernel. -/
theorem fdEntropy_diagonal (γ : DensityMatrix)
    (hS : Summable (fun i => occupationEntropy (γ.n i)))
    (f : CellHilbert) (hf : ‖f‖ = 1) :
    Summable (fun i => fdEntropy (γ.n i) * ‖inner ℂ (γ.vector i) f‖ ^ 2) ∧
      (∑' i, fdEntropy (γ.n i) * ‖inner ℂ (γ.vector i) f‖ ^ 2) ≤
        fdEntropy (inner ℂ f (γ.operator f)).re := by
  let w := fun i => ‖inner ℂ (γ.vector i) f‖ ^ 2
  have hws : Summable w := γ.orthonormal_vector.inner_products_summable f
  have hw1 : (∑' i, w i) ≤ 1 := by
    simpa only [hf, one_pow] using γ.orthonormal_vector.tsum_inner_products_le f
  have hwi (i : ℕ) : w i ≤ 1 :=
    (hws.le_tsum i (fun i _ => sq_nonneg _)).trans hw1
  have hns : Summable (fun i => fdEntropy (γ.n i)) := by
    simpa only [occupationEntropy, neg_neg] using hS.neg
  have hes : Summable (fun i => w i * fdEntropy (γ.n i)) := by
    apply Summable.of_nonneg_of_le (fun i => mul_nonneg (sq_nonneg _)
      (fdEntropy_nonneg (γ.occ_nonneg i) (γ.occ_le_two i))) _ hns
    intro i
    exact (mul_le_mul_of_nonneg_right (hwi i)
      (fdEntropy_nonneg (γ.occ_nonneg i) (γ.occ_le_two i))).trans_eq (one_mul _)
  have hxs : Summable (fun i => w i * γ.n i) := by
    apply Summable.of_nonneg_of_le (fun i => mul_nonneg (sq_nonneg _) (γ.occ_nonneg i)) _ γ.trace_summable
    intro i
    exact (mul_le_mul_of_nonneg_right (hwi i) (γ.occ_nonneg i)).trans_eq (one_mul _)
  refine ⟨by simpa only [mul_comm] using hes, ?_⟩
  have h := fdEntropy_subprobability w γ.n (fun i => sq_nonneg _)
    (fun i => ⟨γ.occ_nonneg i, γ.occ_le_two i⟩) hws hw1 hxs hes
  rw [γ.operator_quadratic]
  simpa only [w, mul_comm] using h

/-- The entropy contributions of one spectral family, tested against a complete basis,
sum back to its trace entropy. This justifies the infinite trace interchange. -/
theorem fdEntropy_basis_trace (γ : DensityMatrix)
    (hS : Summable (fun i => occupationEntropy (γ.n i)))
    (b : HilbertBasis ℕ ℂ CellHilbert) :
    Summable (fun j => ∑' i, fdEntropy (γ.n i) * ‖inner ℂ (γ.vector i) (b j)‖ ^ 2) ∧
      (∑' j, ∑' i, fdEntropy (γ.n i) * ‖inner ℂ (γ.vector i) (b j)‖ ^ 2) =
        -(γ.entropy hS) := by
  have hns : Summable (fun i => fdEntropy (γ.n i)) := by
    simpa only [occupationEntropy, neg_neg] using hS.neg
  have hs : Summable (fun i => fdEntropy (γ.n i) * ‖γ.vector i‖ ^ 2) := by
    simpa only [γ.vector_norm, one_pow, mul_one] using hns
  have hh := nuclear_gram_trace b (fun i => fdEntropy (γ.n i)) γ.vector
    (fun i => fdEntropy_nonneg (γ.occ_nonneg i) (γ.occ_le_two i)) hs
    (fun f => f) (fun _ _ => rfl) (C := 1) (fun f => (one_mul ‖f‖).ge)
  refine ⟨hh.1, ?_⟩
  rw [hh.2]
  simp only [γ.vector_norm, one_pow, mul_one, entropy, occupationEntropy, tsum_neg, neg_neg]

/-- Concavity of positive binary trace entropy, or equivalently convexity of the
negative entropy, for an actual operator mixture with a complete spectral presentation.
The mixture record and its finite entropy are constructed separately, never assumed by
the final grid value-function theorem. -/
theorem entropy_mixture_le (γ η ν : DensityMatrix)
    (hSγ : Summable (fun i => occupationEntropy (γ.n i)))
    (hSη : Summable (fun i => occupationEntropy (η.n i)))
    (hSν : Summable (fun i => occupationEntropy (ν.n i)))
    (b : HilbertBasis ℕ ℂ CellHilbert) (hb : ∀ j, ν.vector j = b j)
    {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a + c = 1)
    (hop : ν.operator = (a : ℂ) • γ.operator + (c : ℂ) • η.operator) :
    ν.entropy hSν ≤ a * γ.entropy hSγ + c * η.entropy hSη := by
  let qγ := fun j => (inner ℂ (b j) (γ.operator (b j))).re
  let qη := fun j => (inner ℂ (b j) (η.operator (b j))).re
  let dγ := fun j => ∑' i, fdEntropy (γ.n i) * ‖inner ℂ (γ.vector i) (b j)‖ ^ 2
  let dη := fun j => ∑' i, fdEntropy (η.n i) * ‖inner ℂ (η.vector i) (b j)‖ ^ 2
  have hqγ j : qγ j ∈ Icc (0 : ℝ) 2 := by
    have h := γ.operator_pauli (b j)
    simpa only [qγ, b.orthonormal.norm_eq_one, one_pow, mul_one, mem_Icc] using h
  have hqη j : qη j ∈ Icc (0 : ℝ) 2 := by
    have h := η.operator_pauli (b j)
    simpa only [qη, b.orthonormal.norm_eq_one, one_pow, mul_one, mem_Icc] using h
  have hn j : ν.n j = a * qγ j + c * qη j := by
    have hh := ν.operator_vector j
    rw [hb j, hop] at hh
    have hi := congrArg (fun f => (inner ℂ (b j) f).re) hh
    change (inner ℂ (b j) ((a : ℂ) • γ.operator (b j) + (c : ℂ) • η.operator (b j))).re =
      (inner ℂ (b j) ((ν.n j : ℂ) • b j)).re at hi
    have hself : inner ℂ (b j) (b j) = 1 := by
      rw [inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one]
      norm_num
    simp only [inner_add_right, inner_smul_right, hself, mul_one, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hi
    exact hi.symm
  have hd j : a * dγ j + c * dη j ≤ fdEntropy (ν.n j) := by
    have hγ := (fdEntropy_diagonal γ hSγ (b j) (b.orthonormal.norm_eq_one j)).2
    have hη := (fdEntropy_diagonal η hSη (b j) (b.orthonormal.norm_eq_one j)).2
    have hj := strictConcaveOn_fdEntropy.concaveOn.2 (hqγ j) (hqη j) ha hc hac
    rw [hn j]
    exact (add_le_add (mul_le_mul_of_nonneg_left hγ ha)
      (mul_le_mul_of_nonneg_left hη hc)).trans hj
  have htγ := fdEntropy_basis_trace γ hSγ b
  have htη := fdEntropy_basis_trace η hSη b
  have htν : Summable (fun i => fdEntropy (ν.n i)) := by
    simpa only [occupationEntropy, neg_neg] using hSν.neg
  have h := ((htγ.1.mul_left a).add (htη.1.mul_left c)).tsum_le_tsum hd htν
  rw [(htγ.1.mul_left a).tsum_add (htη.1.mul_left c), tsum_mul_left, tsum_mul_left,
    htγ.2, htη.2] at h
  have heν : (∑' i, fdEntropy (ν.n i)) = -(ν.entropy hSν) := by
    simp only [entropy, occupationEntropy, tsum_neg, neg_neg]
  rw [heν] at h
  linarith

end ThermalCrystals.GridMinimizer
