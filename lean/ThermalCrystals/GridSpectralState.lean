import ThermalCrystals.GridSpectralBasis

/-!
# Nuclear trace bounds for the spectral Fourier witness

The occupations are obtained from the actual compact operator's eigenbasis. Their
summability is proved from the normalized nuclear representation, rather than assumed.
-/

open MeasureTheory Filter Topology Complex InnerProductSpace
open scoped ENNReal InnerProductSpace ComplexConjugate

noncomputable section

namespace ThermalCrystals.GridMinimizer

theorem sandwich_eigen_diagonal (p : FourierWeights) {σ : Cell → ℝ}
    (hσ0 : ∀ θ, 0 ≤ σ θ) (hσm : AEStronglyMeasurable σ μcell)
    {M : ℝ} (hM : ∀ θ, σ θ ≤ M)
    (hσ : ∀ i, MemLp (densityFeature σ i) 2 μcell)
    (b : HilbertBasis ℕ ℂ CellHilbert) (n : ℕ → ℝ)
    (he : ∀ j, sandwichOperator p σ hσ0 hσ (b j) = (n j : ℂ) • b j) (j : ℕ) :
    n j = ∑' i, p.w i * ‖inner ℂ (b j) (featureVector σ hσ i)‖ ^ 2 := by
  have hroot := root_mul_memLp hσm hM (Lp.memLp (b j))
  have hh := sandwichOperator_inner p hσ0 hσ (b j) hroot
  have hself : inner ℂ (b j) (b j) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one]
    norm_num
  rw [he j, inner_smul_right, hself, mul_one] at hh
  rw [Complex.ofReal_inj.mp hh]
  apply tsum_congr
  intro i
  rw [← inner_featureVector hσ (b j) hroot i, norm_inner_symm]

/-- The spectral occupations of the sandwich are summable, with total trace bounded
by ∫σ. This is proved by finite Bessel sums and the nuclear series. -/
theorem sandwich_eigen_summable (p : FourierWeights) {σ : Cell → ℝ}
    (hσ0 : ∀ θ, 0 ≤ σ θ) (hσm : AEStronglyMeasurable σ μcell)
    {M : ℝ} (hM : ∀ θ, σ θ ≤ M)
    (hσ : ∀ i, MemLp (densityFeature σ i) 2 μcell)
    (b : HilbertBasis ℕ ℂ CellHilbert) (n : ℕ → ℝ) (hn : ∀ j, 0 ≤ n j)
    (he : ∀ j, sandwichOperator p σ hσ0 hσ (b j) = (n j : ℂ) • b j) :
    Summable n ∧ (∑' j, n j) ≤ ∫ θ, σ θ ∂μcell := by
  have hmajor : Summable (fun i => p.w i * ‖featureVector σ hσ i‖ ^ 2) := by
    simpa only [featureVector_norm_sq hσ0 hσ] using
      p.hasSum_one.summable.mul_right (∫ θ, σ θ ∂μcell)
  have hs (j : ℕ) : Summable (fun i =>
      p.w i * ‖inner ℂ (b j) (featureVector σ hσ i)‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun i => mul_nonneg (p.nonneg i) (sq_nonneg _))
      (fun i => ?_) hmajor
    apply mul_le_mul_of_nonneg_left _ (p.nonneg i)
    apply pow_le_pow_left₀ (norm_nonneg _)
    simpa only [b.orthonormal.norm_eq_one, one_mul] using
      norm_inner_le_norm (b j) (featureVector σ hσ i)
  have hfin (s : Finset ℕ) : ∑ j ∈ s, n j ≤ ∫ θ, σ θ ∂μcell := by
    calc
      _ = ∑ j ∈ s, ∑' i, p.w i * ‖inner ℂ (b j) (featureVector σ hσ i)‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ => sandwich_eigen_diagonal p hσ0 hσm hM hσ b n he j
      _ = ∑' i, ∑ j ∈ s, p.w i * ‖inner ℂ (b j) (featureVector σ hσ i)‖ ^ 2 :=
        (Summable.tsum_finsetSum (fun j _ => hs j)).symm
      _ ≤ ∑' i, p.w i * ‖featureVector σ hσ i‖ ^ 2 := by
        apply Summable.tsum_le_tsum _ (summable_sum fun j _ => hs j) hmajor
        intro i
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          (b.orthonormal.sum_inner_products_le (featureVector σ hσ i)) (p.nonneg i)
      _ = _ := by
        simp only [featureVector_norm_sq hσ0 hσ]
        rw [tsum_mul_right, p.hasSum_one.tsum_eq, one_mul]
  exact ⟨summable_of_sum_le hn hfin, Real.tsum_le_of_sum_le hn hfin⟩

/-- Convert an actual Hilbert eigenbasis and summable capped occupations into the
fixed operator-layer record. -/
def basisMatrix (b : HilbertBasis ℕ ℂ CellHilbert) (n : ℕ → ℝ)
    (hn0 : ∀ i, 0 ≤ n i) (hn2 : ∀ i, n i ≤ 2) (hns : Summable n) : DensityMatrix where
  φ i := b i
  n := n
  memL2 i := Lp.memLp (b i)
  orthonormal i j := by
    have hi : inner2 (b i : Cell → ℂ) (b j : Cell → ℂ) = inner ℂ (b i) (b j) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      exact Eventually.of_forall fun θ => by simp [RCLike.inner_apply, mul_comm]
    rw [hi]
    exact orthonormal_iff_ite.mp b.orthonormal i j
  occ_nonneg := hn0
  occ_le_two := hn2
  trace_summable := hns

@[simp] theorem basisMatrix_vector (b : HilbertBasis ℕ ℂ CellHilbert) (n : ℕ → ℝ)
    (hn0 : ∀ i, 0 ≤ n i) (hn2 : ∀ i, n i ≤ 2) (hns : Summable n) (i : ℕ) :
    (basisMatrix b n hn0 hn2 hns).vector i = b i := Lp.toLp_coeFn _ _

/-- The record constructed from the eigenbasis represents the original bounded
operator, since the two continuous maps agree on its complete basis. -/
theorem basisMatrix_operator (b : HilbertBasis ℕ ℂ CellHilbert) (n : ℕ → ℝ)
    (hn0 : ∀ i, 0 ≤ n i) (hn2 : ∀ i, n i ≤ 2) (hns : Summable n)
    (T : CellHilbert →L[ℂ] CellHilbert) (he : ∀ i, T (b i) = (n i : ℂ) • b i) :
    (basisMatrix b n hn0 hn2 hns).operator = T := by
  let γ := basisMatrix b n hn0 hn2 hns
  have hγ (i : ℕ) : γ.operator (b i) = T (b i) := by
    rw [he i, ← basisMatrix_vector b n hn0 hn2 hns i]
    exact γ.operator_vector i
  apply ContinuousLinearMap.ext
  intro f
  have hl := (b.hasSum_repr f).map γ.operator γ.operator.continuous
  have hr := (b.hasSum_repr f).map T T.continuous
  apply hl.unique
  convert hr using 1
  funext i
  simp only [Function.comp_def, map_smul, hγ]

/-- The compact nuclear sandwich has a genuine operator-layer spectral record.
Neither summability nor the representation equality is an input. -/
theorem exists_sandwich_densityMatrix (p : FourierWeights) {σ : Cell → ℝ}
    (hσ0 : ∀ θ, 0 ≤ σ θ) (hσm : AEStronglyMeasurable σ μcell)
    {a M : ℝ} (ha : 0 ≤ a) (hp : ∀ i, p.w i ≤ a) (hM : ∀ θ, σ θ ≤ M)
    (hcap : a * M ≤ 2) :
    ∃ γ : DensityMatrix,
      γ.operator = sandwichOperator p σ hσ0 (densityFeature_memLp hσm hM) ∧
      γ.trace ≤ ∫ θ, σ θ ∂μcell ∧ ∀ i, γ.n i ≤ a * M := by
  let hσ := densityFeature_memLp hσm hM
  let T := sandwichOperator p σ hσ0 hσ
  obtain ⟨b, n, he, hn0, hna⟩ := cell_positive_eigen_hilbertBasis T
    (sandwichOperator_isCompact p hσ0 hσ) (sandwichOperator_isPositive p hσ0 hσ)
    (sandwichOperator_bound p ha hp hσ0 hσm hM)
  have hns := sandwich_eigen_summable p hσ0 hσm hM hσ b n hn0 he
  let hn2 : ∀ i, n i ≤ 2 := fun i => (hna i).trans hcap
  refine ⟨basisMatrix b n hn0 hn2 hns.1,
    basisMatrix_operator b n hn0 hn2 hns.1 T he, hns.2, hna⟩

/-- Strictly positive spectral occupations follow from the operator kernel being zero. -/
theorem occupations_pos_of_injective (γ : DensityMatrix) (hγ : Function.Injective γ.operator) :
    ∀ i, 0 < γ.n i := by
  intro i
  apply lt_of_le_of_ne (γ.occ_nonneg i)
  intro hi
  have hz : γ.operator (γ.vector i) = γ.operator 0 := by
    rw [γ.operator_vector, ← hi]
    simp
  have hvec := hγ hz
  have hn := γ.vector_norm i
  rw [hvec, norm_zero] at hn
  exact zero_ne_one hn

end ThermalCrystals.GridMinimizer
