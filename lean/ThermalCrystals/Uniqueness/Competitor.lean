module

public import ThermalCrystals.Uniqueness.Tails
public import ThermalCrystals.MeasurableEigen

/-! The Gibbs variational inequality in one Bloch fibre, for occupations of an arbitrary Hilbert
basis. -/

open MeasureTheory Filter Set Topology
open scoped ENNReal InnerProductSpace
@[expose] public noncomputable section
namespace ThermalCrystals.Uniqueness

theorem overlap_eq_integral {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (c : HilbertBasis ℕ ℂ (Lp ℂ 2 μcell)) (i j : ℕ) :
    overlap (hilbertBasis E) c i j = ‖inner2 (E.φ i) (c j)‖^2 := by
  rw [overlap,hilbertBasis_apply]
  change ‖inner ℂ ((E.memL2 i).toLp (E.φ i)) (c j)‖^2 = _
  have hh := MeasurableEigen.inner_toLp_eq_inner2 (E.memL2 i) (Lp.memLp (c j))
  rw [Lp.toLp_coeFn] at hh
  rw [hh]

theorem basis_mass (c : HilbertBasis ℕ ℂ (Lp ℂ 2 μcell)) (j : ℕ) :
    (inner2 (c j) (c j)).re = 1 := by
  rw [← MeasurableEigen.inner_toLp_eq_inner2 (Lp.memLp (c j)) (Lp.memLp (c j)),
    Lp.toLp_coeFn,inner_self_eq_norm_sq_to_K,c.orthonormal.norm_eq_one]
  norm_num

/-- For a function of an arbitrary Hilbert basis that lies in the form domain, the mean of the
shifted eigenvalues is at most the shifted form. -/
theorem canonical_basis_shifted_spectral {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (hv : AEStronglyMeasurable v μcell) (E : Eigenbasis L v κ)
    (c : HilbertBasis ℕ ℂ (Lp ℂ 2 μcell)) (C : ℝ)
    (hbound : ∀ f, FormDom v f → -C*(inner2 f f).re ≤ (form L v κ f f).re)
    (j : ℕ) (hj : FormDom v (c j)) :
    Summable (fun i => overlap (hilbertBasis E) c i j*(E.ε i+C)) ∧
      (∑' i, overlap (hilbertBasis E) c i j*(E.ε i+C)) ≤
        (form L v κ (c j) (c j)).re+C := by
  have hh := canonical_semibounded_spectral_le hv E C hbound hj
  simpa only [overlap_eq_integral,basis_mass,mul_one,mul_comm] using hh

/-- The sum of the eigenvalues against the occupations of an arbitrary Hilbert basis converges and
is at most the energy of these occupations. Only the functions with nonzero occupation need to lie
in the form domain. -/
theorem canonical_basis_cross_bound {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (hv : AEStronglyMeasurable v μcell) (E : Eigenbasis L v κ)
    (c : HilbertBasis ℕ ℂ (Lp ℂ 2 μcell)) (C μ : ℝ)
    (hbound : ∀ f, FormDom v f → -C*(inner2 f f).re ≤ (form L v κ f f).re)
    (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j) (htrace : Summable a)
    (hdom : ∀ j, a j ≠ 0 → FormDom v (c j))
    (hQ : Summable fun j => a j*(form L v κ (c j) (c j)).re) :
    Summable (fun p : ℕ × ℕ => overlap (hilbertBasis E) c p.1 p.2*((E.ε p.1-μ)*a p.2)) ∧
      (∑' p : ℕ × ℕ, overlap (hilbertBasis E) c p.1 p.2*((E.ε p.1-μ)*a p.2)) ≤
        (∑' j, a j*(form L v κ (c j) (c j)).re)-μ*(∑' j, a j) := by
  let P := overlap (hilbertBasis E) c
  have hP : ∀ i j, 0 ≤ P i j := overlap_nonneg _ _
  have hε (i : ℕ) : 0 ≤ E.ε i+C := by
    have hh := hbound _ (E.eigen i).1
    rw [(E.eigen i).2 _ (E.eigen i).1,E.orthonormal i i,ite_eq_left rfl,mul_one] at hh
    simp only [Complex.one_re,Complex.ofReal_re,mul_one] at hh
    linarith
  have hr (j : ℕ) : (Summable fun i => P i j*((E.ε i+C)*a j)) ∧
      (∑' i, P i j*((E.ε i+C)*a j)) ≤ a j*((form L v κ (c j) (c j)).re+C) := by
    by_cases hj : a j = 0
    · simp [hj]
    · have hh := canonical_basis_shifted_spectral hv E c C hbound j (hdom j hj)
      have hs : Summable (fun i => P i j*((E.ε i+C)*a j)) := by
        simpa only [P,mul_assoc] using hh.1.mul_right (a j)
      refine ⟨hs,?_⟩
      calc
        _ = (∑' i, P i j*(E.ε i+C))*a j := by simp_rw [← mul_assoc]; rw [tsum_mul_right]
        _ ≤ ((form L v κ (c j) (c j)).re+C)*a j := mul_le_mul_of_nonneg_right hh.2 (ha j)
        _ = _ := mul_comm _ _
  have hmajor : Summable (fun j => a j*((form L v κ (c j) (c j)).re+C)) := by
    convert hQ.add (htrace.mul_left C) using 1; funext j; ring
  have hsum : Summable (fun j => ∑' i, P i j*((E.ε i+C)*a j)) :=
    Summable.of_nonneg_of_le (fun j => tsum_nonneg fun i =>
      mul_nonneg (hP i j) (mul_nonneg (hε i) (ha j))) (fun j => (hr j).2) hmajor
  have hdouble : Summable (fun p : ℕ × ℕ => P p.1 p.2*((E.ε p.1+C)*a p.2)) := by
    have hs : Summable (fun p : ℕ × ℕ => P p.2 p.1*((E.ε p.2+C)*a p.1)) :=
      (summable_prod_of_nonneg (fun p => mul_nonneg (hP p.2 p.1)
        (mul_nonneg (hε p.2) (ha p.1)))).mpr ⟨fun j => (hr j).1,hsum⟩
    exact hs.prod_symm
  have hshift := weighted_columns P hP (overlap_column (hilbertBasis E) c)
    (htrace.mul_left (C+μ))
  have hcross : Summable (fun p : ℕ × ℕ => P p.1 p.2*((E.ε p.1-μ)*a p.2)) := by
    convert hdouble.sub hshift.1 using 1; funext p; ring
  refine ⟨hcross,?_⟩
  have hle : (∑' p : ℕ × ℕ, P p.1 p.2*((E.ε p.1+C)*a p.2)) ≤
      (∑' j, a j*(form L v κ (c j) (c j)).re)+C*(∑' j, a j) := by
    have hswap : (∑' p : ℕ × ℕ, P p.1 p.2*((E.ε p.1+C)*a p.2)) =
        ∑' j, ∑' i, P i j*((E.ε i+C)*a j) := by
      calc
        _ = ∑' p : ℕ × ℕ, P p.2 p.1*((E.ε p.2+C)*a p.1) :=
          (Equiv.prodComm ℕ ℕ).tsum_eq _
        _ = _ := hdouble.prod_symm.tsum_prod' (fun j => (hr j).1)
    rw [hswap]
    refine (hsum.tsum_le_tsum (fun j => (hr j).2) hmajor).trans_eq ?_
    have hh := hQ.tsum_add (htrace.mul_left C)
    convert hh using 1
    · congr 1; funext j; ring
    · rw [tsum_mul_left]
  have heq : (∑' p : ℕ × ℕ, P p.1 p.2*((E.ε p.1-μ)*a p.2)) =
      (∑' p : ℕ × ℕ, P p.1 p.2*((E.ε p.1+C)*a p.2))-(C+μ)*(∑' j, a j) := by
    have hh := hdouble.tsum_sub hshift.1
    have hfun : (fun p : ℕ × ℕ => P p.1 p.2*((E.ε p.1+C)*a p.2)-
        P p.1 p.2*((C+μ)*a p.2)) =
        (fun p : ℕ × ℕ => P p.1 p.2*((E.ε p.1-μ)*a p.2)) := by funext p; ring
    rw [hfun,hshift.2,tsum_mul_left] at hh
    exact hh
  change (∑' p : ℕ × ℕ, P p.1 p.2*((E.ε p.1-μ)*a p.2)) ≤ _
  rw [heq]
  linarith

/-- **The Gibbs variational inequality in one fibre.** The Fermi–Dirac occupations of the
eigenfunctions minimize the free energy among all occupations of all Hilbert bases. -/
theorem canonical_basis_gibbs_le {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (hv : AEStronglyMeasurable v μcell) (E : Eigenbasis L v κ)
    (c : HilbertBasis ℕ ℂ (Lp ℂ 2 μcell)) {β : ℝ} (hβ : 0 < β) (C μ : ℝ)
    (hbound : ∀ f, FormDom v f → -C*(inner2 f f).re ≤ (form L v κ f f).re)
    (a : ℕ → ℝ) (ha : ∀ j, a j ∈ Icc 0 2) (htrace : Summable a)
    (hdom : ∀ j, a j ≠ 0 → FormDom v (c j))
    (hQ : Summable fun j => a j*(form L v κ (c j) (c j)).re)
    (hS : Summable fun j => fdEntropy (a j))
    (hG : Summable fun i => (E.ε i-μ)*fd β μ (E.ε i)-fdEntropy (fd β μ (E.ε i))/β) :
    (∑' i, ((E.ε i-μ)*fd β μ (E.ε i)-fdEntropy (fd β μ (E.ε i))/β)) ≤
      (∑' j, a j*(form L v κ (c j) (c j)).re)-μ*(∑' j, a j)-(∑' j, fdEntropy (a j))/β := by
  have hh := canonical_basis_cross_bound hv E c C μ hbound a (fun j => (ha j).1) htrace hdom hQ
  exact (gibbs_operator_le (hilbertBasis E) c hβ E.ε a ha hG hh.1 hS).trans
    (sub_le_sub_right hh.2 _)

end ThermalCrystals.Uniqueness
