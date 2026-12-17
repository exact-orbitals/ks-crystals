import ThermalCrystals.Uniqueness.Tails
import ThermalCrystals.QuotientCovGradient

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal ComplexConjugate InnerProductSpace
noncomputable section
namespace ThermalCrystals.GammaGround
open ThermalCrystals.Quotient ThermalCrystals.Uniqueness

theorem eigenbasis_has_bottom {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) {β μ : ℝ} (hβ : 0 < β) (hfd : Summable fun i => fd β μ (E.ε i)) :
    ∃ i, ∀ j, E.ε i ≤ E.ε j := by
  let S := {j | E.ε j ≤ E.ε 0}
  have hp := (ENNReal.ofReal_pos.mpr (fd_pos β μ (E.ε 0))).ne'
  have hfin : S.Finite := (ENNReal.finite_const_le_of_tsum_ne_top hfd.tsum_ofReal_ne_top hp).subset
    (fun j hj => ENNReal.ofReal_le_ofReal ((fd_strictAnti hβ μ).antitone hj))
  obtain ⟨i,hi,hle⟩ := Set.exists_min_image S E.ε hfin ⟨0, show E.ε 0 ≤ E.ε 0 from le_rfl⟩
  exact ⟨i,fun j => if hj : E.ε j ≤ E.ε 0 then hle j hj else le_trans hi (le_of_not_ge hj)⟩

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

/-- A minimizer for the actual semibounded canonical form satisfies its weak equation. -/
theorem weakEigen_of_rayleigh_eq {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (hv : AEStronglyMeasurable v μcell) {e : ℝ}
    (hl : ∀ f, FormDom v f → e * (inner2 f f).re ≤ (form L v κ f f).re)
    {g : Cell → ℂ} (hg : FormDom v g)
    (he : (form L v κ g g).re = e * (inner2 g g).re) : IsWeakEigen L v κ g e := by
  let D := formSpace v hv
  let q := formMap L v κ hv - (e : ℂ) • formInner v hv
  have happ (f h : D) : q f h = form L v κ f h - (e : ℂ) * inner2 f h := by
    change form L v κ f h - (e : ℂ) * formInner v hv f h = _
    rw [formInner_apply]
  have hsym (f h : D) : conj (q h f) = q f h := by
    simp only [happ, map_sub, map_mul, Complex.conj_ofReal]
    rw [← form_conj L v κ h.property.1 f.property.1]
    have hi := (formInner_symm v hv).eq h f
    simpa only [formInner_apply] using congrArg (fun z : ℂ => form L v κ f h - (e:ℂ)*z) hi
  have hnon (f : D) : 0 ≤ (q f f).re := by
    rw [happ]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact sub_nonneg.mpr (hl f f.property)
  let _ : PreInnerProductSpace.Core ℂ D := {
    inner := fun x y => q x y
    conj_inner_symm := hsym
    re_inner_nonneg := hnon
    add_left := fun x y z => by simp only [map_add, LinearMap.add_apply]
    smul_left := fun x y r => by simp only [LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul] }
  let x : D := ⟨g,hg⟩
  have hx : (q x x).re = 0 := by
    simp only [happ, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    exact sub_eq_zero.mpr he
  refine ⟨hg, fun ψ hψ => ?_⟩
  let y : D := ⟨ψ,hψ⟩
  have hh := InnerProductSpace.Core.inner_mul_inner_self_le (𝕜 := ℂ) x y
  change ‖q x y‖ * ‖q y x‖ ≤ (q x x).re * (q y y).re at hh
  rw [hx, zero_mul, ← hsym x y, Complex.norm_conj] at hh
  have hz : q y x = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (q y x)])
  have := hsym x y
  rw [hz, map_zero, happ] at this
  exact sub_eq_zero.mp this.symm

/-- A real trial costs exactly the physical free energy of the Bloch phase. -/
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
