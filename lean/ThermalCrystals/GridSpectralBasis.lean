import ThermalCrystals.GridWitnessOperator

/-!
# Spectral bases for the compact Fourier witness

The compact self-adjoint spectral theorem is already proved in Mathlib in the form
that the eigenspaces have zero orthogonal complement. Here it is assembled into an
actual Hilbert basis; no spectral-representation hypothesis is introduced.
-/

open MeasureTheory Filter Topology Complex InnerProductSpace Module Module.End
open scoped ENNReal InnerProductSpace ComplexConjugate

noncomputable section

namespace ThermalCrystals.GridMinimizer

universe u

/-- A compact self-adjoint operator has a Hilbert basis of eigenvectors. The initial
index type is unrestricted; the countable cell-space reindexing is a separate step. -/
theorem exists_eigen_hilbertBasis {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (T : E →L[ℂ] E)
    (hT : IsCompactOperator T) (hs : T.IsSymmetric) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℂ E) (ev : ι → ℂ),
      ∀ i, T (b i) = ev i • b i := by
  classical
  let U (μ : ℂ) := eigenspace (T : Module.End ℂ E) μ
  have hc (μ : ℂ) : IsClosed (U μ : Set E) := T.isClosed_eigenspace μ
  let (μ : ℂ) : CompleteSpace (U μ) := (hc μ).isComplete.completeSpace_coe
  choose w b hb using fun μ : ℂ => exists_hilbertBasis ℂ (U μ)
  let ι := Σ μ : ℂ, w μ
  let v : ι → E := fun i => (b i.1 i.2 : E)
  have ho : Orthonormal ℂ v :=
    hs.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal (fun μ => (b μ).orthonormal)
  let S := Submodule.span ℂ (Set.range v)
  have hU (μ : ℂ) : U μ ≤ S.topologicalClosure := by
    intro y hy
    let yU : U μ := ⟨y, hy⟩
    have hsum : HasSum (fun j => inner ℂ (b μ j) yU • (b μ j : E)) y := by
      have hx := ((b μ).hasSum_repr yU).map (U μ).subtypeL (U μ).subtypeL.continuous
      change HasSum (fun j => (b μ).repr yU j • (b μ j : E)) y at hx
      simpa only [HilbertBasis.repr_apply_apply] using hx
    apply S.isClosed_topologicalClosure.mem_of_tendsto hsum
    exact Eventually.of_forall fun s => Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.le_topologicalClosure S
        (Submodule.subset_span ⟨⟨μ, j⟩, rfl⟩))
  have hd : S.topologicalClosure = ⊤ := by
    have horth : Sᗮ ≤ (⨆ μ, U μ)ᗮ := by
      rw [← Submodule.orthogonal_closure S]
      exact Submodule.orthogonal_le (iSup_le hU)
    have hz : Sᗮ = ⊥ := bot_unique (horth.trans_eq (T.orthogonalComplement_iSup_eigenspaces_eq_bot hT hs))
    rw [← Submodule.orthogonal_orthogonal_eq_closure, hz]
    simp
  let B : HilbertBasis ι ℂ E := HilbertBasis.mk ho (by rw [← hd])
  refine ⟨ι, B, fun i => i.1, fun i => ?_⟩
  have hbi : B i = (b i.1 i.2 : E) := congrFun (HilbertBasis.coe_mk ho _) i
  rw [hbi]
  exact mem_eigenspace_iff.mp (b i.1 i.2).2

/-- Bessel summability against the fixed countable Fourier basis makes every
orthonormal family in the cell Hilbert space countable. -/
theorem cell_orthonormal_countable {ι : Type*} {v : ι → CellHilbert}
    (hv : Orthonormal ℂ v) : Countable ι := by
  classical
  let b : HilbertBasis (Fin 3 → ℤ) ℂ CellHilbert := UnitAddTorus.mFourierBasis (d := Fin 3)
  have hc (n : Fin 3 → ℤ) : Set.Countable {i | inner ℂ (v i) (b n) ≠ 0} := by
    simpa only [Function.support, ne_eq, sq_eq_zero_iff, norm_eq_zero] using
      (hv.inner_products_summable (b n)).countable_support
  apply Set.countable_univ_iff.mp
  apply (Set.countable_iUnion hc).mono
  intro i _
  by_contra hi
  have hz (n : Fin 3 → ℤ) : inner ℂ (v i) (b n) = 0 := by
    by_contra hn
    exact hi (Set.mem_iUnion.mpr ⟨n, hn⟩)
  have hvi : v i = 0 := by
    apply b.repr.injective
    apply lp.ext
    funext n
    rw [show b.repr (0 : CellHilbert) = 0 from map_zero b.repr]
    change b.repr (v i) n = 0
    rw [b.repr_apply_apply, ← inner_conj_symm (b n) (v i), hz n]
    simp
  have hn := hv.1 i
  rw [hvi, norm_zero] at hn
  exact zero_ne_one hn

/-- A Hilbert basis of the cell Hilbert space cannot have finitely many vectors. -/
theorem cell_hilbertBasis_infinite {ι : Type*} (b : HilbertBasis ι ℂ CellHilbert) :
    Infinite ι := by
  classical
  by_contra hi
  let : Finite ι := not_infinite_iff_finite.mp hi
  let : Fintype ι := Fintype.ofFinite ι
  let : Module.Finite ℂ CellHilbert := Module.Finite.of_basis b.toOrthonormalBasis.toBasis
  let c : HilbertBasis (Fin 3 → ℤ) ℂ CellHilbert := UnitAddTorus.mFourierBasis (d := Fin 3)
  exact Module.Finite.not_linearIndependent_of_infinite c c.orthonormal.linearIndependent

/-- Countable spectral eigenbasis in the exact indexing used by DensityMatrix. -/
theorem cell_eigen_hilbertBasis (T : CellHilbert →L[ℂ] CellHilbert)
    (hT : IsCompactOperator T) (hs : T.IsSymmetric) :
    ∃ (b : HilbertBasis ℕ ℂ CellHilbert) (ev : ℕ → ℂ),
      ∀ i, T (b i) = ev i • b i := by
  obtain ⟨ι, b, ev, he⟩ := exists_eigen_hilbertBasis T hT hs
  let : Countable ι := cell_orthonormal_countable b.orthonormal
  let : Infinite ι := cell_hilbertBasis_infinite b
  let e : ℕ ≃ ι := Classical.choice inferInstance
  have ho : Orthonormal ℂ (b ∘ e) := b.orthonormal.comp e e.injective
  have hd : ⊤ ≤ (Submodule.span ℂ (Set.range (b ∘ e))).topologicalClosure := by
    rw [e.surjective.range_comp]
    exact b.dense_span.ge
  let B := HilbertBasis.mk ho hd
  refine ⟨B, ev ∘ e, fun i => ?_⟩
  have hbi : B i = b (e i) := congrFun (HilbertBasis.coe_mk ho hd) i
  rw [hbi]
  exact he (e i)

/-- Positivity makes the spectral values real and nonnegative; a quadratic-form cap
gives the same cap on every eigenvalue. -/
theorem cell_positive_eigen_hilbertBasis (T : CellHilbert →L[ℂ] CellHilbert)
    (hT : IsCompactOperator T) (hp : T.IsPositive) {a : ℝ}
    (hcap : ∀ f, (inner ℂ f (T f)).re ≤ a * ‖f‖ ^ 2) :
    ∃ (b : HilbertBasis ℕ ℂ CellHilbert) (n : ℕ → ℝ),
      (∀ i, T (b i) = (n i : ℂ) • b i) ∧ (∀ i, 0 ≤ n i) ∧ (∀ i, n i ≤ a) := by
  obtain ⟨b, ev, he⟩ := cell_eigen_hilbertBasis T hT hp.isSymmetric
  have hself (i : ℕ) : inner ℂ (b i) (b i) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one i]
    norm_num
  have hpos (i : ℕ) := (ContinuousLinearMap.isPositive_iff_complex T).mp hp (b i)
  have hr (i : ℕ) : ((ev i).re : ℂ) = ev i := by
    have hh := (hpos i).1
    rw [he i, inner_smul_left, hself, mul_one] at hh
    have him := congrArg Complex.im hh
    simp only [ofReal_im, conj_im] at him
    apply Complex.ext
    · rfl
    · simp only [ofReal_im]
      linarith
  refine ⟨b, fun i => (ev i).re, ?_, ?_, ?_⟩
  · intro i
    rw [hr]
    exact he i
  · intro i
    have hh := (hpos i).2
    rw [he i, inner_smul_left, hself, mul_one] at hh
    change 0 ≤ (conj (ev i)).re at hh
    simpa only [conj_re] using hh
  · intro i
    have hh := hcap (b i)
    simpa only [he i, inner_smul_right, hself, mul_one,
      b.orthonormal.norm_eq_one i, one_pow, mul_one] using hh

end ThermalCrystals.GridMinimizer
