module

public import ThermalCrystals.FixedPotentialEigenbasis
public import ThermalCrystals.Ground.GroundFilling
public import ThermalCrystals.InverseVariationalSpectrum
public import ThermalCrystals.GridSpectralBasis
public import ThermalCrystals.InverseCompactProducts
public import ThermalCrystals.MeasurableEigen

/-!
# One fibre: a ground occupation matrix diagonal in an eigenbasis

On one fibre let `G` be an operator with `0 ≤ G ≤ 2` that is `2` on every eigenvector of the fibre
Hamiltonian with negative energy and `0` on every eigenvector with positive energy. Then `G` is
the operator of a density matrix whose orbitals form a complete eigenbasis of the fibre
Hamiltonian, with occupation `2` below zero, `0` above zero and the eigenvalues of `G` on the
finite-dimensional zero eigenspace.
-/

open MeasureTheory Filter Topology Complex InnerProductSpace Module Module.End
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ThermalCrystals.Ground

open SpectralLimit Uniqueness

local notation "H" => Lp ℂ 2 μcell

/-- The vectors of this eigenbasis are the given ones. -/
theorem hilbertBasis_eigenbasisOfResolventBasis (L : Lattice) (v : Cell → ℝ)
    (κ : Fin 3 → ℝ) (c : ℝ) (R : H →L[ℂ] H) (hd : ∀ f, FormDom v ((R f : H) : Cell → ℂ))
    (hR : ∀ f, ∀ g : Cell → ℂ, FormDom v g →
      form L v κ (R f) g + (c : ℂ) * inner2 (R f) g = inner2 f g)
    (b : HilbertBasis ℕ ℂ H) (μ : ℕ → ℝ) (hμ : ∀ i, μ i ≠ 0)
    (he : ∀ i, R (b i) = (μ i : ℂ) • b i) (i : ℕ) :
    hilbertBasis (eigenbasisOfResolventBasis L v κ c R hd hR b μ hμ he) i = b i := by
  rw [hilbertBasis_apply]
  exact Lp.toLp_coeFn _ _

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
  have hw' : MemLp w (ENNReal.ofReal 2) μcell := by rwa [ENNReal.ofReal_ofNat]
  obtain ⟨c, R, hc, hs, hi, hd, hR⟩ := exists_variational_inverse_of_memLp L (by norm_num) hw' κ
  obtain ⟨b, μ, hμ, he'⟩ := exists_real_eigen_hilbertBasis R hc hs hi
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
    · rw [ite_eq_left h, ← hb j, (rule E₀ j).1 h]; norm_num
    · rw [ite_eq_right (not_lt.mpr h.le), ← hb j, (rule E₀ j).2 h]; simp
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
  have hGsymm := isSymmetric_of_occupation_bound G hG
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
  have : FiniteDimensional ℂ V0 := FiniteDimensional.span_of_finite ℂ (Set.finite_range f)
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
  have hb'in (i : ℕ) (h : i ∈ I0) : b' i = (u (σ ⟨i, h⟩) : H) := dite_eq_left h
  have hb'out (i : ℕ) (h : i ∉ I0) : b' i = b i := dite_eq_right h
  have ho' : Orthonormal ℂ b' := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hi : i ∈ I0 <;> by_cases hj : j ∈ I0
    · rw [hb'in i hi, hb'in j hj, hu_inner]
      congr 1
      simp [σ.injective.eq_iff, Subtype.ext_iff]
    · rw [hb'in i hi, hb'out j hj, ← inner_conj_symm, horth _ (u _).2 j hj, map_zero,
        ite_eq_right (fun h : i = j => hj (h ▸ hi))]
    · rw [hb'out i hi, hb'in j hj, horth _ (u _).2 i hi, ite_eq_right (fun h :
        i = j => hi (h ▸ hj))]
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
        rw [ite_eq_left rfl] at h1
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
      simp only [n, dite_eq_left h]
      exact ⟨hq.2.1, by linarith [hq.2.2]⟩
    · simp only [n, dite_eq_right h]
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
    simp only [n, dite_eq_right h]
    exact ite_eq_left hneg
  · have h : i ∉ I0 := fun h => by
      have := (hI0 i).1 h
      change 0 < (μ i)⁻¹ - c at hpos
      change (μ i)⁻¹ - c = 0 at this
      linarith
    change n i = 0
    simp only [n, dite_eq_right h]
    exact ite_eq_right (not_lt.mpr hpos.le)

end ThermalCrystals.Ground
