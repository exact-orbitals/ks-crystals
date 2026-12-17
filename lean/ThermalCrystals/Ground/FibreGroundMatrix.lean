import ThermalCrystals.Ground.CoolingGroundSpectral
import ThermalCrystals.InverseVariationalSpectrum

/-!
# One fibre: a ground occupation matrix diagonal in an eigenbasis

On one fibre, a cap-two
operator `G` that fills every eigenvector of the fibre Hamiltonian with negative energy and
empties every eigenvector with positive energy is the operator of a `DensityMatrix` whose
orbitals form a complete weak eigenbasis of the fibre form, with occupation `2` below zero,
`0` above zero and the eigenvalues of `G` on the (finite-dimensional) zero eigenspace.

* `eigenbasis_of_resolvent_basis`: a Hilbert basis of eigenvectors of the shifted variational
  inverse is a raw weak eigenbasis (the eigen part of `eigenbasis_of_variational_inverse`).
* `fibre_ground_matrix`: the per-fibre construction.
-/

open MeasureTheory Filter Topology Complex InnerProductSpace Module Module.End
open scoped ENNReal InnerProductSpace ComplexConjugate

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ThermalCrystals.Ground

open Passage Uniqueness

local notation "H" => Lp ℂ 2 μcell

universe u

/-- A compact self-adjoint operator has a Hilbert basis of eigenvectors. -/
private theorem exists_eigen_hilbertBasis' {E : Type u} [NormedAddCommGroup E]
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

private theorem cell_orthonormal_countable' {ι : Type*} {v : ι → H}
    (hv : Orthonormal ℂ v) : Countable ι := by
  classical
  let b : HilbertBasis (Fin 3 → ℤ) ℂ H := UnitAddTorus.mFourierBasis (d := Fin 3)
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
    rw [show b.repr (0 : H) = 0 from map_zero b.repr]
    change b.repr (v i) n = 0
    rw [b.repr_apply_apply, ← inner_conj_symm (b n) (v i), hz n]
    simp
  have hn := hv.1 i
  rw [hvi, norm_zero] at hn
  exact zero_ne_one hn

private theorem cell_hilbertBasis_infinite' {ι : Type*} (b : HilbertBasis ι ℂ H) :
    Infinite ι := by
  classical
  by_contra hi
  let : Finite ι := not_infinite_iff_finite.mp hi
  let : Fintype ι := Fintype.ofFinite ι
  let : Module.Finite ℂ H := Module.Finite.of_basis b.toOrthonormalBasis.toBasis
  let c : HilbertBasis (Fin 3 → ℤ) ℂ H := UnitAddTorus.mFourierBasis (d := Fin 3)
  exact Module.Finite.not_linearIndependent_of_infinite c c.orthonormal.linearIndependent

/-- A compact symmetric operator on the cell space has an `ℕ`-indexed Hilbert basis of
eigenvectors. -/
theorem cell_eigen_hilbertBasis' (T : H →L[ℂ] H) (hT : IsCompactOperator T)
    (hs : T.IsSymmetric) :
    ∃ (b : HilbertBasis ℕ ℂ H) (ev : ℕ → ℂ), ∀ i, T (b i) = ev i • b i := by
  obtain ⟨ι, b, ev, he⟩ := exists_eigen_hilbertBasis' T hT hs
  let : Countable ι := cell_orthonormal_countable' b.orthonormal
  let : Infinite ι := cell_hilbertBasis_infinite' b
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

private theorem inner_raw' (f : H) {g : Cell → ℂ} (hg : MemLp g 2 μcell) :
    inner ℂ f (hg.toLp g) = inner2 f g := by
  simpa only [Lp.toLp_coeFn] using Uniqueness.raw_inner_toLp (Lp.memLp f) hg

/-- A Hilbert basis of eigenvectors of an injective shifted variational inverse, with real
nonzero eigenvalues, is a raw weak eigenbasis of the fibre form with the shift removed. -/
def eigenbasisOfResolventBasis (L : Lattice) (v : Cell → ℝ) (κ : Fin 3 → ℝ) (c : ℝ)
    (R : H →L[ℂ] H) (hd : ∀ f, FormDom v ((R f : H) : Cell → ℂ))
    (hR : ∀ f, ∀ g : Cell → ℂ, FormDom v g →
      form L v κ (R f) g + (c : ℂ) * inner2 (R f) g = inner2 f g)
    (b : HilbertBasis ℕ ℂ H) (μ : ℕ → ℝ) (hμ : ∀ i, μ i ≠ 0)
    (he : ∀ i, R (b i) = (μ i : ℂ) • b i) : Eigenbasis L v κ where
  φ i := b i
  ε i := (μ i)⁻¹ - c
  memL2 i := Lp.memLp (b i)
  orthonormal i j := by
    rw [← inner_raw' (b i) (Lp.memLp (b j)), Lp.toLp_coeFn]
    exact orthonormal_iff_ite.mp b.orthonormal i j
  complete f hf horth := by
    have hz : hf.toLp f = 0 := by
      apply b.repr.injective
      ext i
      rw [map_zero]
      change b.repr (hf.toLp f) i = 0
      rw [b.repr_apply_apply, inner_raw', horth i]
    have h := hf.coeFn_toLp
    rw [hz] at h
    exact h.symm.trans (Lp.coeFn_zero ℂ 2 μcell)
  eigen i := by
    let F := ((μ i : ℂ))⁻¹ • b i
    have hμc : (μ i : ℂ) ≠ 0 := by exact_mod_cast hμ i
    have hF : R F = b i := by
      rw [map_smul, he i, smul_smul, inv_mul_cancel₀ hμc, one_smul]
    refine ⟨hF ▸ hd F, fun g hg => ?_⟩
    have hu := hR F g hg
    rw [hF, ← inner_raw' F hg.1.1] at hu
    change _ + _ = inner ℂ (((μ i : ℂ))⁻¹ • b i) (hg.1.1.toLp g) at hu
    rw [inner_smul_left, inner_raw', map_inv₀, Complex.conj_ofReal] at hu
    push_cast
    linear_combination hu

theorem hilbertBasis_eigenbasisOfResolventBasis (L : Lattice) (v : Cell → ℝ)
    (κ : Fin 3 → ℝ) (c : ℝ) (R : H →L[ℂ] H) (hd : ∀ f, FormDom v ((R f : H) : Cell → ℂ))
    (hR : ∀ f, ∀ g : Cell → ℂ, FormDom v g →
      form L v κ (R f) g + (c : ℂ) * inner2 (R f) g = inner2 f g)
    (b : HilbertBasis ℕ ℂ H) (μ : ℕ → ℝ) (hμ : ∀ i, μ i ≠ 0)
    (he : ∀ i, R (b i) = (μ i : ℂ) • b i) (i : ℕ) :
    hilbertBasis (eigenbasisOfResolventBasis L v κ c R hd hR b μ hμ he) i = b i := by
  rw [hilbertBasis_apply]
  exact Lp.toLp_coeFn _ _

/-- For a real L² potential every fibre has a compact, symmetric, injective shifted
variational inverse. -/
theorem exists_fibre_variational_inverse (L : Lattice) {v : Cell → ℝ} (hv : MemLp v 2 μcell)
    (κ : Fin 3 → ℝ) :
    ∃ (c : ℝ) (R : H →L[ℂ] H), IsCompactOperator R ∧ R.IsSymmetric ∧ Function.Injective R ∧
      (∀ f, FormDom v ((R f : H) : Cell → ℂ)) ∧
      ∀ f, ∀ g : Cell → ℂ, FormDom v g →
        form L v κ (R f) g + (c : ℂ) * inner2 (R f) g = inner2 f g := by
  have hp : (3 : ℝ) / 2 < 2 := by norm_num
  have hv' : MemLp v (ENNReal.ofReal 2) μcell := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num]; exact hv
  let W := lpNorm v (ENNReal.ofReal 2) μcell
  have hW : 0 ≤ W := lpNorm_nonneg
  have hn : eLpNorm v (ENNReal.ofReal 2) μcell ≤ ENNReal.ofReal W :=
    (ofReal_lpNorm hv').ge
  obtain ⟨D, _, hD⟩ := lp_ball_shift_all_momenta L hp hW
  let S := D + L.kin κ 0
  let a := kinCoercConst L / 4
  have ha : 0 < a := div_pos (kinCoercConst_pos L) (by norm_num)
  have h (g : Cell → ℂ) (hg : MemH1 g) := hD κ v hn g hg
  have hlo (g : Cell → ℂ) (hg : MemH1 g) :
      a * cellEnergy g ≤ (form L v κ g g).re + S * (inner2 g g).re := by
    have hnon : 0 ≤ (inner2 g g).re := by
      rw [Uniqueness.inner2_self_re hg.1]
      exact integral_nonneg fun _ => sq_nonneg _
    exact (le_add_of_nonneg_right hnon).trans (h g hg).2
  obtain ⟨R, hc, hd, hR⟩ := exists_cell_variational_inverse L hp hv' κ S ha
    (fun g hg => (h g hg).1) hlo
  have hv1 : Integrable v μcell := hv.integrable one_le_two
  exact ⟨S, R, hc, isSymmetric_of_variational_inverse L v κ S R hd hR,
    injective_of_variational_inverse L hv1 κ S R hR, hd, hR⟩

/-- Spin-summed Fermi–Dirac occupation at `β = 1`: at least one at nonpositive energy. -/
private theorem one_le_fd_of_nonpos {e : ℝ} (he : e ≤ 0) : 1 ≤ fd 1 0 e := by
  unfold fd
  rw [le_div_iff₀ (by positivity)]
  have := Real.exp_le_one_iff.mpr (by simpa using he)
  simp only [one_mul, sub_zero]
  linarith

/-- One fibre: a cap-two operator obeying the ground-state rule for every complete eigenbasis
of the fibre Hamiltonian is the operator of a density matrix diagonal in one such eigenbasis,
with occupation two below zero energy and zero above. -/
theorem fibre_ground_matrix (L : Lattice) {w : Cell → ℝ} (hw : MemLp w 2 μcell)
    {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ) (G : H →L[ℂ] H)
    (hG : ∀ x, (inner ℂ x (G x)).im = 0 ∧ 0 ≤ (inner ℂ x (G x)).re ∧
      (inner ℂ x (G x)).re ≤ 2 * ‖x‖ ^ 2)
    (rule : ∀ (E : Eigenbasis L w κ) (i : ℕ),
      (E.ε i < 0 → G (hilbertBasis E i) = (2 : ℂ) • hilbertBasis E i) ∧
      (0 < E.ε i → G (hilbertBasis E i) = 0)) :
    ∃ (D : DensityMatrix) (E : Eigenbasis L w κ), D.φ = E.φ ∧ D.operator = G ∧
      ∀ i, (E.ε i < 0 → D.n i = 2) ∧ (0 < E.ε i → D.n i = 0) := by
  classical
  obtain ⟨c, R, hc, hs, hi, hd, hR⟩ := exists_fibre_variational_inverse L hw κ
  obtain ⟨b, ev, he⟩ := cell_eigen_hilbertBasis' R hc hs
  have hev0 (i : ℕ) : ev i ≠ 0 := by
    intro h0
    have h := he i
    rw [h0, zero_smul, ← map_zero R] at h
    have hn := b.orthonormal.norm_eq_one i
    rw [hi h, norm_zero] at hn
    exact zero_ne_one hn
  have hreal (i : ℕ) : (((ev i).re : ℝ) : ℂ) = ev i := by
    have hconj := hs.conj_eigenvalue_eq_self (hasEigenvalue_of_hasEigenvector
      (show HasEigenvector (R : Module.End ℂ H) (ev i) (b i) from
        ⟨mem_eigenspace_iff.mpr (he i), b.orthonormal.ne_zero i⟩))
    apply Complex.ext
    · simp
    · have him := congrArg Complex.im hconj
      simp only [Complex.conj_im] at him
      simp only [Complex.ofReal_im]; linarith
  let μ : ℕ → ℝ := fun i => (ev i).re
  have hμ (i : ℕ) : μ i ≠ 0 := fun h => hev0 i (by rw [← hreal i]; simp [μ] at h ⊢; exact h)
  have he' (i : ℕ) : R (b i) = (μ i : ℂ) • b i := by rw [hreal i]; exact he i
  let E₀ := eigenbasisOfResolventBasis L w κ c R hd hR b μ hμ he'
  have hb (i : ℕ) : hilbertBasis E₀ i = b i :=
    hilbertBasis_eigenbasisOfResolventBasis L w κ c R hd hR b μ hμ he' i
  -- finitely many nonpositive energies
  have hsum := ((GibbsFormBounds.of_memLp_two (L := L) hw).occupation hκ E₀ one_pos 0).1
  have hfin : {i | E₀.ε i ≤ 0}.Finite := by
    have h := hsum.tendsto_cofinite_zero.eventually (gt_mem_nhds one_pos)
    refine (Filter.eventually_cofinite.mp h).subset fun i hi => ?_
    exact not_lt.mpr (one_le_fd_of_nonpos hi)
  have hfin0 : {i | E₀.ε i = 0}.Finite :=
    hfin.subset fun i (h : E₀.ε i = 0) => show E₀.ε i ≤ 0 from h.le
  let I0 : Finset ℕ := hfin0.toFinset
  have hI0 (i : ℕ) : i ∈ I0 ↔ E₀.ε i = 0 := by simp [I0]
  -- the operator outside the zero level
  have hGout (j : ℕ) (hj : j ∉ I0) :
      G (b j) = (((if E₀.ε j < 0 then 2 else 0 : ℝ)) : ℂ) • b j := by
    have hne : E₀.ε j ≠ 0 := fun h => hj ((hI0 j).2 h)
    rcases lt_or_gt_of_ne hne with h | h
    · rw [if_pos h, ← hb j, (rule E₀ j).1 h]; norm_num
    · rw [if_neg (not_lt.mpr h.le), ← hb j, (rule E₀ j).2 h]; simp
  -- the zero eigenspace
  let f : I0 → H := fun i => b i
  have hfo : Orthonormal ℂ f := b.orthonormal.comp _ Subtype.val_injective
  let V0 : Submodule ℂ H := Submodule.span ℂ (Set.range f)
  have horth (x : H) (hx : x ∈ V0) (j : ℕ) (hj : j ∉ I0) : inner ℂ (b j) x = 0 := by
    have hle : V0 ≤ (ℂ ∙ b j)ᗮ := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
      have hij : j ≠ i.val := fun h => hj (h ▸ i.2)
      exact b.orthonormal.inner_eq_zero hij
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hle hx)
  have hmem (y : H) (hy : ∀ j, j ∉ I0 → inner ℂ (b j) y = 0) : y ∈ V0 := by
    have hsum := b.hasSum_repr y
    have hfin' : HasSum (fun i => b.repr y i • b i) (∑ i ∈ I0, b.repr y i • b i) :=
      hasSum_sum_of_ne_finset_zero fun i hi => by rw [b.repr_apply_apply, hy i hi, zero_smul]
    rw [hsum.unique hfin']
    exact Submodule.sum_mem _ fun i hi =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
  have hGsymm := isSymmetric_of_capTwo G hG
  have hGV (x : H) (hx : x ∈ V0) : G x ∈ V0 := by
    refine hmem _ fun j hj => ?_
    have h := hGsymm (b j) x
    simp only [ContinuousLinearMap.coe_coe] at h
    rw [← h, hGout j hj, inner_smul_left, horth x hx j hj, mul_zero]
  have hcinv (i : ℕ) (hi0 : i ∈ I0) : μ i = c⁻¹ := by
    have h : (μ i)⁻¹ - c = 0 := (hI0 i).1 hi0
    rw [← inv_inv (μ i), sub_eq_zero.mp h]
  have hRV (x : H) (hx : x ∈ V0) : R x = ((c⁻¹ : ℝ) : ℂ) • x := by
    have hle : V0 ≤ eigenspace (R : Module.End ℂ H) ((c⁻¹ : ℝ) : ℂ) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, mem_eigenspace_iff]
      change R (b i) = _ • b i
      rw [he' i, hcinv i i.2]
    exact mem_eigenspace_iff.mp (hle hx)
  -- finite-dimensional diagonalization on the zero eigenspace
  haveI : FiniteDimensional ℂ V0 := FiniteDimensional.span_of_finite ℂ (Set.finite_range f)
  let Gr : V0 →ₗ[ℂ] V0 := (G : H →ₗ[ℂ] H).restrict hGV
  have hGr : Gr.IsSymmetric := hGsymm.restrict_invariant hGV
  have hcard : finrank ℂ V0 = Fintype.card I0 := finrank_span_eq_card hfo.linearIndependent
  let u := hGr.eigenvectorBasis (rfl : finrank ℂ V0 = finrank ℂ V0)
  let lam := hGr.eigenvalues (rfl : finrank ℂ V0 = finrank ℂ V0)
  let σ : I0 ≃ Fin (finrank ℂ V0) := Fintype.equivFinOfCardEq hcard.symm
  have hu_inner (k l : Fin (finrank ℂ V0)) :
      inner ℂ (u k : H) (u l : H) = if k = l then 1 else 0 := by
    rw [← Submodule.coe_inner]
    exact orthonormal_iff_ite.mp u.orthonormal k l
  have hGu (k : Fin (finrank ℂ V0)) : G (u k : H) = ((lam k : ℝ) : ℂ) • (u k : H) := by
    have h := hGr.apply_eigenvectorBasis (rfl : finrank ℂ V0 = finrank ℂ V0) k
    have h' := congrArg Subtype.val h
    rw [Submodule.coe_smul] at h'
    exact h'
  -- the joint eigenbasis
  let b' : ℕ → H := fun i => if h : i ∈ I0 then (u (σ ⟨i, h⟩) : H) else b i
  have hb'in (i : ℕ) (h : i ∈ I0) : b' i = (u (σ ⟨i, h⟩) : H) := dif_pos h
  have hb'out (i : ℕ) (h : i ∉ I0) : b' i = b i := dif_neg h
  have ho' : Orthonormal ℂ b' := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hi : i ∈ I0 <;> by_cases hj : j ∈ I0
    · rw [hb'in i hi, hb'in j hj, hu_inner]
      congr 1
      simp [σ.injective.eq_iff, Subtype.ext_iff]
    · rw [hb'in i hi, hb'out j hj, ← inner_conj_symm, horth _ (u _).2 j hj, map_zero,
        if_neg (fun h : i = j => hj (h ▸ hi))]
    · rw [hb'out i hi, hb'in j hj, horth _ (u _).2 i hi, if_neg (fun h : i = j => hi (h ▸ hj))]
    · rw [hb'out i hi, hb'out j hj]
      exact orthonormal_iff_ite.mp b.orthonormal i j
  have hspan : Submodule.span ℂ (Set.range b) ≤ Submodule.span ℂ (Set.range b') := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    by_cases hj : j ∈ I0
    · let x : V0 := ⟨b j, Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩⟩
      have hx : b j = ∑ k, inner ℂ (u k) x • (u k : H) := by
        have h := congrArg Subtype.val (u.sum_repr' x)
        simpa only [Submodule.coe_sum, Submodule.coe_smul] using h.symm
      rw [SetLike.mem_coe, hx]
      refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      refine ⟨(σ.symm k).val, ?_⟩
      rw [hb'in _ (σ.symm k).2]
      simp
    · exact Submodule.subset_span ⟨j, hb'out j hj⟩
  have hd' : ⊤ ≤ (Submodule.span ℂ (Set.range b')).topologicalClosure :=
    b.dense_span.ge.trans (Submodule.topologicalClosure_mono hspan)
  let B := HilbertBasis.mk ho' hd'
  have hB (i : ℕ) : B i = b' i := congrFun (HilbertBasis.coe_mk ho' hd') i
  have he'' (i : ℕ) : R (B i) = (μ i : ℂ) • B i := by
    rw [hB]
    by_cases h : i ∈ I0
    · rw [hb'in i h, hRV _ (u _).2, hcinv i h]
    · rw [hb'out i h]; exact he' i
  let E := eigenbasisOfResolventBasis L w κ c R hd hR B μ hμ he''
  -- occupations
  let n : ℕ → ℝ := fun i => if h : i ∈ I0 then lam (σ ⟨i, h⟩) else
    if E₀.ε i < 0 then 2 else 0
  have hGB (i : ℕ) : G (B i) = (n i : ℂ) • B i := by
    rw [hB]
    by_cases h : i ∈ I0
    · rw [hb'in i h, hGu]; simp [n, h]
    · rw [hb'out i h, hGout i h]; simp [n, h]
  have hn_bounds (i : ℕ) : 0 ≤ n i ∧ n i ≤ 2 := by
    by_cases h : i ∈ I0
    · have hq := hG (u (σ ⟨i, h⟩) : H)
      have hnorm : ‖(u (σ ⟨i, h⟩) : H)‖ = 1 := by
        have h1 := hu_inner (σ ⟨i, h⟩) (σ ⟨i, h⟩)
        rw [if_pos rfl] at h1
        have h2 := inner_self_eq_norm_sq (𝕜 := ℂ) (u (σ ⟨i, h⟩) : H)
        rw [h1] at h2
        have h3 : RCLike.re (1 : ℂ) = 1 := by simp
        rw [h3] at h2
        nlinarith [norm_nonneg (u (σ ⟨i, h⟩) : H)]
      have hin : inner ℂ (u (σ ⟨i, h⟩) : H) (G (u (σ ⟨i, h⟩) : H)) =
          ((lam (σ ⟨i, h⟩) : ℝ) : ℂ) := by
        rw [hGu, inner_smul_right, inner_self_eq_norm_sq_to_K, hnorm]; simp
      rw [hin, hnorm] at hq
      simp only [Complex.ofReal_re] at hq
      simp only [n, dif_pos h]
      exact ⟨hq.2.1, by linarith [hq.2.2]⟩
    · simp only [n, dif_neg h]
      split_ifs <;> norm_num
  have hn_supp : (Function.support n).Finite := by
    refine hfin.subset fun i hi => ?_
    by_contra hpos
    have hpos' : 0 < E₀.ε i := lt_of_not_ge hpos
    have h : i ∉ I0 := fun h => by rw [(hI0 i).1 h] at hpos'; exact lt_irrefl _ hpos'
    apply hi
    simp [n, h, not_lt.mpr hpos'.le]
  let D : DensityMatrix :=
    { φ := E.φ
      n := n
      memL2 := E.memL2
      orthonormal := E.orthonormal
      occ_nonneg := fun i => (hn_bounds i).1
      occ_le_two := fun i => (hn_bounds i).2
      trace_summable := summable_of_ne_finset_zero (s := hn_supp.toFinset)
        fun i hi => by simpa [Function.mem_support] using hi }
  have hDv (i : ℕ) : D.vector i = B i := Lp.toLp_coeFn _ _
  refine ⟨D, E, rfl, ?_, fun i => ⟨fun hneg => ?_, fun hpos => ?_⟩⟩
  · apply ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr B.dense_span)
    rintro _ ⟨i, rfl⟩
    rw [← hDv i, D.operator_vector, hDv i, hGB i]
  · have h : i ∉ I0 := fun h => by
      have := (hI0 i).1 h
      change (μ i)⁻¹ - c < 0 at hneg
      change (μ i)⁻¹ - c = 0 at this
      linarith
    change n i = 2
    simp only [n, dif_neg h]
    exact if_pos hneg
  · have h : i ∉ I0 := fun h => by
      have := (hI0 i).1 h
      change 0 < (μ i)⁻¹ - c at hpos
      change (μ i)⁻¹ - c = 0 at this
      linarith
    change n i = 0
    simp only [n, dif_neg h]
    exact if_neg (not_lt.mpr hpos.le)

end ThermalCrystals.Ground
