import ThermalCrystals.GammaVariational
import ThermalCrystals.MeasurableEigen

/-! Spectral resolution of the real Γ ground at another quasi-momentum.
The difference of the kinetic symbols defines an L² vector already on H¹. -/
open MeasureTheory Filter Complex
open scoped ENNReal ComplexConjugate InnerProductSpace
noncomputable section
namespace ThermalCrystals.GridMinimizer
open ThermalCrystals.Quotient ThermalCrystals.Uniqueness

private theorem kinetic_shift_symbol (L : Lattice) (κ : Fin 3 → ℝ) (n : Fin 3 → ℤ) :
    L.kin κ n - L.kin 0 n = L.kin κ 0 + ∑ i, L.momentum κ 0 i * L.momentum 0 n i := by
  have hadd : L.momentum κ n = L.momentum 0 n + L.momentum κ 0 := by
    have he : (fun j : Fin 3 => (n j : ℝ) + κ j) = (fun j => (n j : ℝ)) + κ := rfl
    simp [Lattice.momentum,he,Matrix.mulVec_add,smul_add]
  unfold Lattice.kin
  rw [hadd]
  simp only [Pi.add_apply,Fin.sum_univ_three]
  ring

/-- Acting on its second argument, the difference of the κ and Γ forms is an L² pairing.
Its Fourier multiplier is the difference of the two kinetic symbols. -/
theorem exists_form_shift_vector (L : Lattice) (κ : Fin 3 → ℝ) {f : Cell → ℂ} (hf : MemH1 f) :
    ∃ d : Lp ℂ 2 μcell,
      (∀ n, coeff d n = ((L.kin κ n - L.kin 0 n : ℝ) : ℂ) * coeff f n) ∧
      ∀ (v : Cell → ℝ) (h : Cell → ℂ), MemH1 h →
        form L v κ h f - form L v 0 h f = inner2 h d := by
  let b := UnitAddTorus.mFourierBasis (d := Fin 3)
  let d : Lp ℂ 2 μcell := b.repr.symm ((L.kin κ 0 : ℂ) • b.repr (cellToLp hf.1) +
    ∑ i, (-I * (L.momentum κ 0 i : ℂ)) • b.repr (covGrad L 0 hf i))
  have hd n : coeff d n = ((L.kin κ n - L.kin 0 n : ℝ) : ℂ) * coeff f n := by
    rw [coeff_coeFn_eq_repr,kinetic_shift_symbol]
    dsimp only [d,b]
    rw [LinearIsometryEquiv.apply_symm_apply]
    simp only [lp.coeFn_add,lp.coeFn_smul,lp.coeFn_sum,
      Pi.add_apply, Pi.smul_apply,Finset.sum_apply,smul_eq_mul]
    rw [← coeff_eq_repr hf.1 n]
    simp only [← coeff_coeFn_eq_repr,coeff_covGrad,
      Complex.ofReal_add,Complex.ofReal_sum,Complex.ofReal_mul,add_mul,Finset.sum_mul]
    apply congrArg ((L.kin κ 0 : ℂ) * coeff f n + ·)
    apply Finset.sum_congr rfl
    intro i _
    ring_nf
    simp
  refine ⟨d,hd,?_⟩
  intro v h hh
  unfold form
  rw [add_sub_add_right_eq_sub]
  unfold kinForm
  rw [← (summable_kinForm L κ hh hf).tsum_sub (summable_kinForm L 0 hh hf),
    ← (hasSum_coeff_pair hh.1 (Lp.memLp d)).tsum_eq]
  apply tsum_congr
  intro n
  rw [hd,Complex.ofReal_sub]
  ring

private theorem eigenbasis_parseval_pair {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) {f d : Cell → ℂ} (hf : MemLp f 2 μcell) (hd : MemLp d 2 μcell) :
    HasSum (fun n => inner2 f (E.φ n) * inner2 (E.φ n) d) (inner2 f d) := by
  have h := (hilbertBasis E).hasSum_inner_mul_inner (hf.toLp f) (hd.toLp d)
  rw [raw_inner_toLp] at h
  refine h.congr_fun fun n => ?_
  rw [hilbertBasis_apply]
  change _ = inner ℂ (hf.toLp f) ((E.memL2 n).toLp (E.φ n)) *
    inner ℂ ((E.memL2 n).toLp (E.φ n)) (hd.toLp d)
  rw [raw_inner_toLp,raw_inner_toLp]

/-- Exact spectral first gap moment of a normalized real Γ eigenfunction in any supplied
κ eigenbasis. The energy on the right is half the squared physical quasi-momentum. -/
theorem real_gamma_gap_hasSum {L : Lattice} {v g : Cell → ℝ} {ε : ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (he : IsWeakEigen L v 0 (fun x => (g x : ℂ)) ε)
    (hn : (∫ x, (g x)^2 ∂μcell) = 1) :
    HasSum (fun n => (E.ε n - ε) * ‖inner2 (E.φ n) (fun x => (g x : ℂ))‖^2) (L.kin κ 0) := by
  let f := fun x => (g x : ℂ)
  obtain ⟨d,_,hD⟩ := exists_form_shift_vector L κ he.1.1
  have hcoord n : inner2 (E.φ n) d = ((E.ε n - ε : ℝ) : ℂ) * inner2 (E.φ n) f := by
    have hg := congrArg (starRingEnd ℂ) (he.2 (E.φ n) (E.eigen n).1)
    simp only [map_mul,Complex.conj_ofReal,← MeasurableEigen.inner2_conj,
      ← Uniqueness.form_conj L v 0 he.1.1 (E.eigen n).1.1] at hg
    rw [← hD v _ (E.eigen n).1.1,(E.eigen n).2 _ he.1,hg,Complex.ofReal_sub]
    ring
  have hmass : (inner2 f f).re = 1 := by
    rw [inner2_self_re he.1.1.1]
    simpa only [f, Complex.norm_real,Real.norm_eq_abs,sq_abs] using hn
  have hdiag : (inner2 f d).re = L.kin κ 0 := by
    rw [← hD v _ he.1.1, GammaGround.real_trial_form L v κ he.1.1]
    simp only [add_sub_cancel_left,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero]
    change L.kin κ 0 * (inner2 f f).re = _
    rw [hmass,mul_one]
  have hh := (eigenbasis_parseval_pair E he.1.1.1 (Lp.memLp d)).mapL Complex.reCLM
  change HasSum _ (inner2 f d).re at hh
  rw [hdiag] at hh
  refine hh.congr_fun fun n => ?_
  change (E.ε n - ε)*‖inner2 (E.φ n) f‖^2 = (inner2 f (E.φ n) * inner2 (E.φ n) d).re
  rw [hcoord, MeasurableEigen.inner2_conj (E.φ n) f, mul_left_comm,Complex.conj_mul',
    ← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]

end ThermalCrystals.GridMinimizer
