import ThermalCrystals.Passage
import ThermalCrystals.Uniqueness.SpectralEnergy
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Weak eigenbases from fixed-potential variational solutions

The compact-operator diagonalization and the reindexing on cell L² below specialize
the proof of `GridSpectralBasis` to the operator of the shifted fibre form.
-/
open MeasureTheory Filter Topology Complex InnerProductSpace Module Module.End
open scoped ENNReal InnerProductSpace ComplexConjugate

noncomputable section

namespace ThermalCrystals.Passage

private abbrev CellHilbert := Lp ℂ 2 μcell

universe u

/-- A compact self-adjoint operator has a Hilbert basis of eigenvectors. The initial
index type is unrestricted; the countable cell-space reindexing is a separate step. -/
private theorem exists_eigen_hilbertBasis {E : Type u} [NormedAddCommGroup E]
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
private theorem cell_orthonormal_countable {ι : Type*} {v : ι → CellHilbert}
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
private theorem cell_hilbertBasis_infinite {ι : Type*} (b : HilbertBasis ι ℂ CellHilbert) :
    Infinite ι := by
  classical
  by_contra hi
  let : Finite ι := not_infinite_iff_finite.mp hi
  let : Fintype ι := Fintype.ofFinite ι
  let : Module.Finite ℂ CellHilbert := Module.Finite.of_basis b.toOrthonormalBasis.toBasis
  let c : HilbertBasis (Fin 3 → ℤ) ℂ CellHilbert := UnitAddTorus.mFourierBasis (d := Fin 3)
  exact Module.Finite.not_linearIndependent_of_infinite c c.orthonormal.linearIndependent

/-- Countable spectral eigenbasis in the exact indexing used by DensityMatrix. -/
private theorem cell_eigen_hilbertBasis (T : CellHilbert →L[ℂ] CellHilbert)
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

private theorem inner_raw (f : CellHilbert) {g : Cell → ℂ} (hg : MemLp g 2 μcell) :
    inner ℂ f (hg.toLp g) = inner2 f g := by
  simpa only [Lp.toLp_coeFn] using Uniqueness.raw_inner_toLp (Lp.memLp f) hg

/-- Diagonalization of a compact injective symmetric variational inverse produces the
actual raw weak eigenbasis of the fibre. The energy shift is removed from each inverse
eigenvalue; the defining weak equation is tested on the full physical form domain. -/
theorem eigenbasis_of_variational_inverse (L : Lattice) (v : Cell → ℝ) (κ : Fin 3 → ℝ) (c : ℝ)
    (R : Lp ℂ 2 μcell →L[ℂ] Lp ℂ 2 μcell) (hc : IsCompactOperator R)
    (hs : R.IsSymmetric) (hi : Function.Injective R)
    (hd : ∀ f, FormDom v ((R f : Lp ℂ 2 μcell) : Cell → ℂ))
    (hR : ∀ f, ∀ g : Cell → ℂ, FormDom v g →
      form L v κ (R f) g + (c : ℂ) * inner2 (R f) g = inner2 f g) :
    Nonempty (Eigenbasis L v κ) := by
  classical
  obtain ⟨b, μ, he⟩ := cell_eigen_hilbertBasis R hc hs
  have hμ (i : ℕ) : μ i ≠ 0 := by
    intro h0
    have h := he i
    rw [h0, zero_smul, ← map_zero R] at h
    have hn := b.orthonormal.norm_eq_one i
    rw [hi h, norm_zero] at hn
    exact zero_ne_one hn
  have hr (i : ℕ) : (μ i).re = μ i := by
    have hconj := hs.conj_eigenvalue_eq_self (hasEigenvalue_of_hasEigenvector
      (show HasEigenvector (R : Module.End ℂ CellHilbert) (μ i) (b i) from
        ⟨mem_eigenspace_iff.mpr (he i), b.orthonormal.ne_zero i⟩))
    apply Complex.ext
    · simp
    · have him := congrArg Complex.im hconj
      simp only [Complex.conj_im] at him
      simp only [Complex.ofReal_im]; linarith
  refine ⟨⟨fun i => b i, fun i => (μ i).re⁻¹-c, fun i => Lp.memLp (b i), ?_, ?_, ?_⟩⟩
  · intro i j
    rw [← inner_raw (b i) (Lp.memLp (b j)), Lp.toLp_coeFn]
    exact orthonormal_iff_ite.mp b.orthonormal i j
  · intro f hf horth
    have hz : hf.toLp f = 0 := by
      apply b.repr.injective
      ext i
      rw [map_zero]
      change b.repr (hf.toLp f) i = 0
      rw [b.repr_apply_apply, inner_raw, horth i]
    have h := hf.coeFn_toLp
    rw [hz] at h
    exact h.symm.trans (Lp.coeFn_zero ℂ 2 μcell)
  · intro i
    let F := (μ i)⁻¹ • b i
    have hF : R F = b i := by simp [F, he i, smul_smul, hμ i]
    refine ⟨hF ▸ hd F, fun g hg => ?_⟩
    have hu := hR F g hg
    rw [hF, ← inner_raw F hg.1.1] at hu
    change _ + _ = inner ℂ ((μ i)⁻¹ • b i) (hg.1.1.toLp g) at hu
    rw [inner_smul_left, inner_raw, ← hr i, map_inv₀, Complex.conj_ofReal] at hu
    push_cast
    linear_combination hu

private theorem inner_classes (f g : CellHilbert) : inner ℂ f g = inner2 f g := by
  simpa only [Lp.toLp_coeFn] using inner_raw f (Lp.memLp g)

/-- The Hermitian shifted variational identity makes the L² solution operator symmetric. -/
theorem isSymmetric_of_variational_inverse (L : Lattice) (v : Cell → ℝ) (κ : Fin 3 → ℝ) (c : ℝ)
    (R : Lp ℂ 2 μcell →L[ℂ] Lp ℂ 2 μcell) (hd : ∀ f, FormDom v (R f))
    (hR : ∀ f, ∀ g : Cell → ℂ, FormDom v g →
      form L v κ (R f) g + (c : ℂ) * inner2 (R f) g = inner2 f g) : R.IsSymmetric := by
  intro f g
  have hf := hR f (R g) (hd g)
  have hg := congrArg (starRingEnd ℂ) (hR g (R f) (hd f))
  simp only [map_add, map_mul, Complex.conj_ofReal,
    ← inner_classes, inner_conj_symm] at hg hf
  rw [← Uniqueness.form_conj L v κ (hd g).1 (hd f).1] at hg
  exact hg.symm.trans hf

/-- All Fourier modes are available as form tests for an integrable potential, so the
shifted weak solver has trivial kernel. -/
theorem injective_of_variational_inverse (L : Lattice) {v : Cell → ℝ}
    (hv : Integrable v μcell) (κ : Fin 3 → ℝ) (c : ℝ)
    (R : Lp ℂ 2 μcell →L[ℂ] Lp ℂ 2 μcell)
    (hR : ∀ f, ∀ g : Cell → ℂ, FormDom v g →
      form L v κ (R f) g + (c : ℂ) * inner2 (R f) g = inner2 f g) : Function.Injective R := by
  intro f g h
  let b : HilbertBasis (Fin 3 → ℤ) ℂ CellHilbert := UnitAddTorus.mFourierBasis (d := Fin 3)
  apply b.repr.injective
  ext n
  have hm := memH1_mFourier n
  have htest : FormDom v (UnitAddTorus.mFourier n) := by
    refine ⟨hm, ?_⟩
    simpa only [norm_mFourier_apply, one_pow, mul_one, ← Real.norm_eq_abs] using hv.norm
  have hvn : hm.1.toLp (UnitAddTorus.mFourier n) = b n := by
    rw [show b n = UnitAddTorus.mFourierLp 2 n from congrFun UnitAddTorus.coe_mFourierBasis n]
    apply Lp.ext
    exact hm.1.coeFn_toLp.trans (UnitAddTorus.coeFn_mFourierLp 2 n).symm
  have h1 := hR f (UnitAddTorus.mFourier n) htest
  rw [h, hR g (UnitAddTorus.mFourier n) htest, ← inner_raw g hm.1, ← inner_raw f hm.1, hvn] at h1
  change b.repr f n = b.repr g n
  rw [b.repr_apply_apply, b.repr_apply_apply, ← inner_conj_symm (b n) f,
    ← inner_conj_symm (b n) g, h1]

end ThermalCrystals.Passage
