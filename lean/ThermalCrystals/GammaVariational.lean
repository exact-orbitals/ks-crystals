module

public import ThermalCrystals.Uniqueness.Tails
public import ThermalCrystals.QuotientCovGradient

/-! The variational principle for the lowest eigenvalue of a Bloch fibre, and the form of a real
function at quasimomentum `κ`. -/

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal ComplexConjugate InnerProductSpace
@[expose] public noncomputable section
namespace ThermalCrystals.GammaGround
open ThermalCrystals.Quotient ThermalCrystals.Uniqueness

/-- Summability of the Fermi–Dirac occupations forces the eigenvalues to have a smallest element.
-/
theorem eigenbasis_has_bottom {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) {β μ : ℝ} (hβ : 0 < β) (hfd : Summable fun i => fd β μ (E.ε i)) :
    ∃ i, ∀ j, E.ε i ≤ E.ε j := by
  let S := {j | E.ε j ≤ E.ε 0}
  have hp := (ENNReal.ofReal_pos.mpr (fd_pos β μ (E.ε 0))).ne'
  have hfin : S.Finite := (ENNReal.finite_const_le_of_tsum_ne_top hfd.tsum_ofReal_ne_top hp).subset
    (fun j hj => ENNReal.ofReal_le_ofReal ((fd_strictAnti hβ μ).antitone hj))
  obtain ⟨i,hi,hle⟩ := Set.exists_min_image S E.ε hfin ⟨0, show E.ε 0 ≤ E.ε 0 from le_rfl⟩
  exact ⟨i,fun j => if hj : E.ε j ≤ E.ε 0 then hle j hj else le_trans hi (le_of_not_ge hj)⟩

/-- A lower bound for all eigenvalues is a lower bound for the quadratic form. -/
theorem spectral_rayleigh {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (hv : AEStronglyMeasurable v μcell) (E : Eigenbasis L v κ)
    {e C : ℝ} (he : ∀ j, e ≤ E.ε j)
    (hC : ∀ f, FormDom v f → -C * (inner2 f f).re ≤ (form L v κ f f).re)
    {f : Cell → ℂ} (hf : FormDom v f) :
    e * (inner2 f f).re ≤ (form L v κ f f).re := by
  obtain ⟨_,h⟩ := canonical_shifted_spectral_le hv E C e hC hf
  have hge : 0 ≤ ∑' i, (E.ε i-e) * ‖inner2 (E.φ i) f‖^2 :=
    tsum_nonneg fun i => mul_nonneg (sub_nonneg.mpr (he i)) (sq_nonneg _)
  linarith

/-- For real `g` the form at `κ` is the form at `0` plus `|κ|²/2 ∫ g²`, written with the kinetic
symbol. -/
theorem real_trial_form (L : Lattice) (v : Cell → ℝ) (κ : Fin 3 → ℝ)
    {g : Cell → ℝ} (hg : MemH1 fun x => (g x : ℂ)) :
    form L v κ (fun x => (g x : ℂ)) (fun x => (g x : ℂ)) =
      form L v 0 (fun x => (g x : ℂ)) (fun x => (g x : ℂ)) +
      (L.kin κ 0 : ℂ) * inner2 (fun x => (g x : ℂ)) (fun x => (g x : ℂ)) := by
  let f := fun x => (g x : ℂ)
  let d := covGrad L 0 hg
  have hcomp (i : Fin 3) :
      inner2 (covGrad L κ hg i) (covGrad L κ hg i) =
        inner2 (d i) (d i) + (L.momentum κ 0 i : ℂ)^2 * inner2 f f := by
    let b := I * (L.momentum κ 0 i : ℂ)
    have hd : (fun x => conj (d i x)) =ᵐ[μcell] d i :=
      covGrad_zero_conj_ae L hg (Eventually.of_forall fun x => Complex.conj_ofReal _) i
    have hrep : (covGrad L κ hg i : Cell → ℂ) =ᵐ[μcell] fun x => d i x + b * f x := by
      rw [covGrad_eq_zero_add]
      filter_upwards [Lp.coeFn_add (d i) (b • hg.1.toLp f), Lp.coeFn_smul b (hg.1.toLp f),
        hg.1.coeFn_toLp] with x hx hy hz
      change (d i + b • hg.1.toLp f : Lp ℂ 2 μcell) x = _
      rw [hx]
      change d i x + (b • hg.1.toLp f : Lp ℂ 2 μcell) x = _
      rw [hy]
      change d i x + b * (hg.1.toLp f) x = _
      rw [hz]
    unfold inner2
    rw [← integral_const_mul, ← integral_add (inner2_pair_integrable (Lp.memLp _) (Lp.memLp _))
      ((inner2_pair_integrable hg.1 hg.1).const_mul _)]
    apply integral_congr_ae
    filter_upwards [hd,hrep] with x hreal hgrad
    simp only [hgrad, map_add, map_mul, hreal, b, f, Complex.conj_I, Complex.conj_ofReal]
    ring_nf
    simp [Complex.I_sq]
  unfold form
  rw [kinForm_eq_covGrad L κ hg hg, kinForm_eq_covGrad L 0 hg hg]
  simp_rw [hcomp]
  unfold Lattice.kin
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_sum, Complex.ofReal_pow]
  dsimp only [d, f]
  ring

end ThermalCrystals.GammaGround
