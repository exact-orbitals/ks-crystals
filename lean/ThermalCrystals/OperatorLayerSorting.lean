import ThermalCrystals.OperatorLayerNormality
import ThermalCrystals.OperatorLayerOrder

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace
noncomputable section
namespace ThermalCrystals.OperatorLayerSorting
open DensityMatrix OperatorLayerOrder

lemma finite_le_of_summable {n : ℕ → ℝ} (hn : Summable n) (hn0 : ∀ i, 0 ≤ n i)
    {t : ℝ} (ht : 0 < t) : {i | t ≤ n i}.Finite := by
  have he := (Metric.tendsto_nhds.1 hn.tendsto_cofinite_zero) t ht
  have hf := Filter.eventually_cofinite.1 he
  simpa only [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (hn0 _), not_lt] using hf

/-- A lexicographically locally finite set of indices has a decreasing occupation
ordering. Its image is exactly the given index set. -/
lemma sorted_index_of_finite_initial {ι : Type*} [Infinite ι] (n : ℕ → ℝ)
    (ind : ι → ℕ) (hind : Function.Injective ind)
    (hfin : ∀ a : ι, {b : ι | toLex (-n (ind b), ind b) ≤
      (toLex (-n (ind a), ind a) : ℝ ×ₗ ℕ)}.Finite) :
    ∃ j : ℕ → ℕ, Function.Injective j ∧ Antitone (fun k => n (j k)) ∧
      ∀ a : ι, ∃ k, j k = ind a := by
  classical
  let f : ι → ℝ ×ₗ ℕ := fun a => toLex (-n (ind a), ind a)
  have hf : Function.Injective f := by
    intro a b h
    exact hind (congrArg (fun x : ℝ ×ₗ ℕ => (ofLex x).2) h)
  let α := Set.range f
  let e : ι ≃ α := Equiv.ofInjective f hf
  let : Infinite α := Infinite.of_injective e e.injective
  have hIic (b : α) : (Set.Iic b).Finite := by
    apply ((hfin (e.symm b)).image e).subset
    intro a ha
    refine ⟨e.symm a, ?_, by simp⟩
    have hfa : f (e.symm a) = a.1 := congrArg Subtype.val (e.apply_symm_apply a)
    have hfb : f (e.symm b) = b.1 := congrArg Subtype.val (e.apply_symm_apply b)
    change f (e.symm a) ≤ f (e.symm b)
    rw [hfa, hfb]
    exact ha
  obtain ⟨g, hg⟩ := exists_strictMono_equiv_of_finite_Iic α hIic
  let q : ℕ ≃ ι := g.trans e.symm
  refine ⟨fun k => ind (q k), hind.comp q.injective, ?_, ?_⟩
  · intro i j hij
    have h := Prod.Lex.monotone_fst (g i).1 (g j).1 (hg.monotone hij)
    have hfi : f (q i) = (g i).1 := congrArg Subtype.val (e.apply_symm_apply (g i))
    have hfj : f (q j) = (g j).1 := congrArg Subtype.val (e.apply_symm_apply (g j))
    have hn : -n (ind (q i)) ≤ -n (ind (q j)) := by
      change (ofLex (f (q i))).1 ≤ (ofLex (f (q j))).1
      rw [hfi, hfj]
      exact h
    linarith
  · intro a
    exact ⟨q.symm a, by simp⟩

/-- Every nonnegative summable occupation family has a decreasing injective enumeration
covering every positive slot. Infinite zero tails are omitted when positive slots are infinite;
when only finitely many slots are positive, zero slots fill the remaining indices. -/
theorem sorted_support_injection {n : ℕ → ℝ} (hn : Summable n) (hn0 : ∀ i, 0 ≤ n i) :
    ∃ j : ℕ → ℕ, Function.Injective j ∧ Antitone (fun k => n (j k)) ∧
      ∀ i, n i ≠ 0 → ∃ k, j k = i := by
  classical
  by_cases hs : (Function.support n).Finite
  · have hfin (a : ℕ) : {b : ℕ | toLex (-n b, b) ≤ (toLex (-n a, a) : ℝ ×ₗ ℕ)}.Finite := by
      apply (hs.union (Set.finite_Iic a)).subset
      intro b hb
      by_cases hnb : n b = 0
      · right
        have hlex := Prod.Lex.le_iff.1 hb
        rcases hlex with h | h
        · dsimp only [ofLex_toLex] at h
          rw [hnb, neg_zero] at h
          linarith [hn0 a]
        · exact h.2
      · exact Or.inl hnb
    obtain ⟨j, hj, hanti, hc⟩ := sorted_index_of_finite_initial n id Function.injective_id hfin
    exact ⟨j, hj, hanti, fun i _ => hc i⟩
  · let ι := Function.support n
    let : Infinite ι := Set.Infinite.to_subtype hs
    have hfin (a : ι) : {b : ι | toLex (-n b.1, b.1) ≤ (toLex (-n a.1, a.1) : ℝ ×ₗ ℕ)}.Finite := by
      have ha : 0 < n a.1 := lt_of_le_of_ne (hn0 a.1) a.2.symm
      have hf : {b : ι | n a.1 ≤ n b.1}.Finite :=
        (finite_le_of_summable hn hn0 ha).preimage (f := fun b : ι => b.1) Subtype.val_injective.injOn
      apply hf.subset
      intro b hb
      have h := Prod.Lex.monotone_fst (toLex (-n b.1, b.1) : ℝ ×ₗ ℕ) (toLex (-n a.1, a.1)) hb
      change -n b.1 ≤ -n a.1 at h
      exact neg_le_neg_iff.mp h
    obtain ⟨j, hj, hanti, hc⟩ := sorted_index_of_finite_initial n Subtype.val Subtype.val_injective hfin
    refine ⟨j, hj, hanti, fun i hi => hc ⟨i, hi⟩⟩

lemma tsum_comp_eq_of_support_covered {G : Type*} [AddCommMonoid G] [TopologicalSpace G]
    (f : ℕ → G) {j : ℕ → ℕ} (hj : Function.Injective j)
    (hc : Function.support f ⊆ Set.range j) : (∑' i, f (j i)) = ∑' i, f i := by
  let e := Equiv.ofInjective j hj
  exact (e.tsum_eq (fun x : Set.range j => f x.1)).trans (tsum_subtype_eq_of_support_subset hc)

/-- A decreasing spectral presentation exists for every density matrix. This compresses
positive support when necessary, rather than claiming a false full-index sorting permutation. -/
theorem exists_sorted_matrix_with_sums (γ : DensityMatrix) : ∃ η : DensityMatrix,
    Antitone η.n ∧ η.operator = γ.operator ∧
      ∀ f : ℝ → ℝ, f 0 = 0 →
        (Summable (fun i => f (η.n i)) ↔ Summable (fun i => f (γ.n i))) ∧
        (∑' i, f (η.n i)) = ∑' i, f (γ.n i) := by
  obtain ⟨j, hj, hanti, hc⟩ := sorted_support_injection γ.trace_summable γ.occ_nonneg
  let η : DensityMatrix := {
    φ i := γ.φ (j i)
    n i := γ.n (j i)
    memL2 i := γ.memL2 (j i)
    orthonormal i k := by simpa only [hj.eq_iff] using γ.orthonormal (j i) (j k)
    occ_nonneg i := γ.occ_nonneg (j i)
    occ_le_two i := γ.occ_le_two (j i)
    trace_summable := γ.trace_summable.comp_injective hj }
  refine ⟨η, hanti, ?_, ?_⟩
  · change (∑' i, (γ.n (j i) : ℂ) • InnerProductSpace.rankOne ℂ (γ.vector (j i)) (γ.vector (j i))) =
      ∑' i, (γ.n i : ℂ) • InnerProductSpace.rankOne ℂ (γ.vector i) (γ.vector i)
    apply tsum_comp_eq_of_support_covered (fun i => (γ.n i : ℂ) •
      InnerProductSpace.rankOne ℂ (γ.vector i) (γ.vector i)) hj
    intro i hi
    apply hc i
    intro hz
    apply hi
    simp [hz]
  · intro f hf
    have hz (i : ℕ) (hi : i ∉ Set.range j) : f (γ.n i) = 0 := by
      have hn : γ.n i = 0 := by
        by_contra hn
        exact hi (hc i hn)
      rw [hn, hf]
    exact ⟨hj.summable_iff hz, tsum_comp_eq_of_support_covered _ hj
      (fun i hi => by by_contra h; exact hi (hz i h))⟩

/-- A decreasing presentation preserves the actual bounded operator. -/
theorem exists_sorted_matrix (γ : DensityMatrix) : ∃ η : DensityMatrix,
    Antitone η.n ∧ η.operator = γ.operator := by
  obtain ⟨η, hn, hOp, _⟩ := exists_sorted_matrix_with_sums γ
  exact ⟨η, hn, hOp⟩

end ThermalCrystals.OperatorLayerSorting
