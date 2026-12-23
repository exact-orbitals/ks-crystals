module

public import ThermalCrystals.SpectralLimitCompactness
public import ThermalCrystals.Uniqueness.SpectralEnergy
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import ThermalCrystals.GridSpectralBasis
public import ThermalCrystals.MeasurableEigen

/-! A compact solution operator of the shifted form of a Bloch fibre has an orthonormal basis of
eigenvectors, which are weak eigenfunctions of the fibre. -/

open MeasureTheory Filter Topology Complex InnerProductSpace Module Module.End
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section

namespace ThermalCrystals.SpectralLimit

open GridMinimizer (CellHilbert cell_eigen_hilbertBasis)

private theorem inner_toLp_eq_integral (f : CellHilbert) {g : Cell → ℂ} (hg : MemLp g 2 μcell) :
    inner ℂ f (hg.toLp g) = inner2 f g := by
  simpa only [Lp.toLp_coeFn] using MeasurableEigen.inner_toLp_eq_inner2 (Lp.memLp f) hg

/-- A compact, symmetric and injective operator on `L²` of the cell has an orthonormal basis of
eigenvectors with nonzero real eigenvalues. -/
theorem exists_real_eigen_hilbertBasis (R : CellHilbert →L[ℂ] CellHilbert)
    (hc : IsCompactOperator R) (hs : R.IsSymmetric) (hi : Function.Injective R) :
    ∃ (b : HilbertBasis ℕ ℂ CellHilbert) (μ : ℕ → ℝ),
      (∀ i, μ i ≠ 0) ∧ ∀ i, R (b i) = (μ i : ℂ) • b i := by
  obtain ⟨b, μ, he⟩ := cell_eigen_hilbertBasis R hc hs
  have hr (i : ℕ) : (μ i).re = μ i := by
    have hconj := hs.conj_eigenvalue_eq_self (hasEigenvalue_of_hasEigenvector
      (show HasEigenvector (R : Module.End ℂ CellHilbert) (μ i) (b i) from
        ⟨mem_eigenspace_iff.mpr (he i), b.orthonormal.ne_zero i⟩))
    apply Complex.ext
    · simp
    · have him := congrArg Complex.im hconj
      simp only [Complex.conj_im] at him
      simp only [Complex.ofReal_im]; linarith
  refine ⟨b, fun i => (μ i).re, fun i (h0 : (μ i).re = 0) => ?_, fun i =>
    (he i).trans (congrArg (fun z : ℂ => z • b i) (hr i).symm)⟩
  have h := he i
  rw [← hr i, h0, ofReal_zero, zero_smul, ← map_zero R] at h
  have hn := b.orthonormal.norm_eq_one i
  rw [hi h, norm_zero] at hn
  exact zero_ne_one hn

/-- Let `R f` be the weak solution `u` of `(h_k + c) u = f`. An orthonormal basis of eigenvectors of
`R` with nonzero real eigenvalues `μ` is a weak eigenbasis of the fibre, with eigenvalues
`μ⁻¹ - c`. -/
def eigenbasisOfResolventBasis (L : Lattice) (v : Cell → ℝ) (κ : Fin 3 → ℝ) (c : ℝ)
    (R : CellHilbert →L[ℂ] CellHilbert) (hd : ∀ f, FormDom v ((R f : CellHilbert) : Cell → ℂ))
    (hR : ∀ f, ∀ g : Cell → ℂ, FormDom v g →
      form L v κ (R f) g + (c : ℂ) * inner2 (R f) g = inner2 f g)
    (b : HilbertBasis ℕ ℂ CellHilbert) (μ : ℕ → ℝ) (hμ : ∀ i, μ i ≠ 0)
    (he : ∀ i, R (b i) = (μ i : ℂ) • b i) : Eigenbasis L v κ where
  φ i := b i
  ε i := (μ i)⁻¹ - c
  memL2 i := Lp.memLp (b i)
  orthonormal i j := by
    rw [← inner_toLp_eq_integral (b i) (Lp.memLp (b j)), Lp.toLp_coeFn]
    exact orthonormal_iff_ite.mp b.orthonormal i j
  complete f hf horth := by
    have hz : hf.toLp f = 0 := by
      apply b.repr.injective
      ext i
      rw [map_zero]
      change b.repr (hf.toLp f) i = 0
      rw [b.repr_apply_apply, inner_toLp_eq_integral, horth i]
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
    rw [hF, ← inner_toLp_eq_integral F hg.1.1] at hu
    change _ + _ = inner ℂ (((μ i : ℂ))⁻¹ • b i) (hg.1.1.toLp g) at hu
    rw [inner_smul_left, inner_toLp_eq_integral, map_inv₀, Complex.conj_ofReal] at hu
    push_cast
    linear_combination hu

/-- Let `R` be compact, symmetric and injective, with `R f` the weak solution `u` of `(h_k + c) u
= f`. Then the fibre has an orthonormal basis of weak eigenfunctions. -/
theorem eigenbasis_of_variational_inverse (L : Lattice) (v : Cell → ℝ) (κ : Fin 3 → ℝ) (c : ℝ)
    (R : Lp ℂ 2 μcell →L[ℂ] Lp ℂ 2 μcell) (hc : IsCompactOperator R)
    (hs : R.IsSymmetric) (hi : Function.Injective R)
    (hd : ∀ f, FormDom v ((R f : Lp ℂ 2 μcell) : Cell → ℂ))
    (hR : ∀ f, ∀ g : Cell → ℂ, FormDom v g →
      form L v κ (R f) g + (c : ℂ) * inner2 (R f) g = inner2 f g) :
    Nonempty (Eigenbasis L v κ) := by
  obtain ⟨b, μ, hμ, he⟩ := exists_real_eigen_hilbertBasis R hc hs hi
  exact ⟨eigenbasisOfResolventBasis L v κ c R hd hR b μ hμ he⟩

private theorem inner_classes (f g : CellHilbert) : inner ℂ f g = inner2 f g := by
  simpa only [Lp.toLp_coeFn] using inner_toLp_eq_integral f (Lp.memLp g)

/-- The solution operator of the shifted form is symmetric. -/
theorem isSymmetric_of_variational_inverse (L : Lattice) (v : Cell → ℝ) (κ : Fin 3 → ℝ) (c : ℝ)
    (R : Lp ℂ 2 μcell →L[ℂ] Lp ℂ 2 μcell) (hd : ∀ f, FormDom v (R f))
    (hR : ∀ f, ∀ g : Cell → ℂ, FormDom v g →
      form L v κ (R f) g + (c : ℂ) * inner2 (R f) g = inner2 f g) : R.IsSymmetric := by
  intro f g
  have hf := hR f (R g) (hd g)
  have hg := congrArg (starRingEnd ℂ) (hR g (R f) (hd f))
  simp only [map_add, map_mul, Complex.conj_ofReal,
    ← inner_classes, inner_conj_symm] at hg hf
  rw [← Uniqueness.form_conj L v κ] at hg
  exact hg.symm.trans hf

/-- For an integrable potential the solution operator is injective, since every Fourier mode may
be used as a test function. -/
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
  rw [h, hR g (UnitAddTorus.mFourier n) htest, ← inner_toLp_eq_integral g hm.1, ← inner_toLp_eq_integral f hm.1, hvn] at h1
  change b.repr f n = b.repr g n
  rw [b.repr_apply_apply, b.repr_apply_apply, ← inner_conj_symm (b n) f,
    ← inner_conj_symm (b n) g, h1]

end ThermalCrystals.SpectralLimit
