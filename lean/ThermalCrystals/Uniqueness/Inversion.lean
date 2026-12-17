import ThermalCrystals.Uniqueness.Operator
open MeasureTheory Filter Set Topology
open scoped ENNReal InnerProductSpace
noncomputable section
namespace ThermalCrystals.Uniqueness

/-- Scalar FD inversion preserves the chemical-potential shift exactly. -/
theorem fd_eq_iff_shift {β μ μ' ε ε' : ℝ} (hβ : 0 < β) :
    fd β μ ε = fd β μ' ε' ↔ ε - μ = ε' - μ' := by
  have he (u z : ℝ) : fd β u z = fd β 0 (z - u) := by simp only [fd, sub_zero]
  rw [he μ ε, he μ' ε']
  exact (fd_strictAnti hβ 0).injective.eq_iff

/-- Every strictly positive level of a summable real family is finite. -/
theorem finite_positive_level {ι : Type*} {a : ι → ℝ} (ha : Summable a)
    {t : ℝ} (ht : 0 < t) : {i | a i = t}.Finite := by
  have he := ha.tendsto_cofinite_zero.eventually (eventually_lt_nhds ht)
  have hfin : {i | ¬ a i < t}.Finite := mem_cofinite.mp he
  exact hfin.subset (fun i hi => by change ¬ a i < t; rw [hi]; exact lt_irrefl _)

/-- Equal trace-summable density operators give a finite expansion of each
positive-occupation basis vector in the other basis. -/
theorem finite_matching_expansion {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ι η : Type*}
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis η ℂ H) (f : ι → ℝ) (a : η → ℝ)
    (hf : Summable f) (ha : Summable a)
    (heq : occupationOperator b f hf = occupationOperator c a ha) (i : ι) (hi : 0 < f i) :
    ∃ s : Finset η, (∀ j ∈ s, a j = f i) ∧
      b i = ∑ j ∈ s, inner ℂ (c j) (b i) • c j := by
  classical
  have hfin := finite_positive_level ha hi
  have hm := (occupationOperator_eq_iff b c f a hf ha).mp heq
  refine ⟨hfin.toFinset, ?_, ?_⟩
  · intro j hj
    exact hfin.mem_toFinset.mp hj
  · have hz (j : η) (hj : j ∉ hfin.toFinset) : c.repr (b i) j • c j = 0 := by
      have hne : a j ≠ f i := by simpa only [hfin.mem_toFinset, mem_ofPred_eq] using hj
      have hinner : inner ℂ (c j) (b i) = 0 := by
        by_contra hnonzero
        have hreverse : inner ℂ (b i) (c j) ≠ 0 := by
          intro hz
          apply hnonzero
          rw [← inner_conj_symm (c j) (b i), hz]
          simp
        have hp : overlap b c i j ≠ 0 := by
          simpa only [overlap, ne_eq, sq_eq_zero_iff, norm_eq_zero] using hreverse
        exact hne (hm i j hp).symm
      rw [c.repr_apply_apply, hinner, zero_smul]
    calc
      b i = ∑' j, c.repr (b i) j • c j := (c.hasSum_repr (b i)).tsum_eq.symm
      _ = ∑ j ∈ hfin.toFinset, c.repr (b i) j • c j := tsum_eq_sum hz
      _ = _ := by simp_rw [c.repr_apply_apply]

/-- In the FD case every coefficient in the finite expansion has the same
shifted energy. This is spectral inversion without unbounded functional calculus. -/
theorem fd_finite_matching_expansion {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ι η : Type*}
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis η ℂ H) {β μ μ' : ℝ} (hβ : 0 < β)
    (ε : ι → ℝ) (ε' : η → ℝ)
    (hf : Summable fun i => fd β μ (ε i)) (ha : Summable fun j => fd β μ' (ε' j))
    (heq : occupationOperator b (fun i => fd β μ (ε i)) hf =
      occupationOperator c (fun j => fd β μ' (ε' j)) ha) (i : ι) :
    ∃ s : Finset η, (∀ j ∈ s, ε' j - μ' = ε i - μ) ∧
      b i = ∑ j ∈ s, inner ℂ (c j) (b i) • c j := by
  obtain ⟨s, hs, he⟩ := finite_matching_expansion b c _ _ hf ha heq i (fd_pos β μ (ε i))
  exact ⟨s, fun j hj => (fd_eq_iff_shift hβ).mp (hs j hj), he⟩
end ThermalCrystals.Uniqueness
