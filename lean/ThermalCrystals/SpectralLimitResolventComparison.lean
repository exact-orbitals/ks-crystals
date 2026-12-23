module

public import ThermalCrystals.SpectralLimitResolvent
public import ThermalCrystals.SpectralLimitCompactness
public import ThermalCrystals.InverseCompactProducts
public import ThermalCrystals.MeasurableEigen

/-! The difference of the resolvents of two Bloch fibres is bounded by the difference of their
forms. The bound is proved for finite combinations of eigenfunctions and extended by density. -/

@[expose] public noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal ComplexConjugate InnerProductSpace
namespace ThermalCrystals.SpectralLimit
open Uniqueness
local notation "H" => Lp ℂ 2 μcell

/-- The common-shift coercivity property in reduced coordinates. -/
def CoerciveShift (L : Lattice) (v : Cell → ℝ) (κ : Fin 3 → ℝ) (a S : ℝ) : Prop :=
  ∀ f : Cell → ℂ, MemH1 f → a * fourierEnergy f + (inner2 f f).re ≤
    (form L v κ f f).re + S*(inner2 f f).re

/-- A finite combination of eigenfunctions, as an element of `L²`. -/
private def block {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (s : Finset ℕ) (z : ℕ → ℂ) : H :=
  ∑ i ∈ s, z i • hilbertBasis E i

/-- A finite combination of eigenfunctions, as an element of the form domain. -/
private def rawBlock {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (hv : AEStronglyMeasurable v μcell) (E : Eigenbasis L v κ) (s : Finset ℕ)
    (z : ℕ → ℂ) : formSpace v hv :=
  ∑ i ∈ s, z i • (⟨E.φ i, (E.eigen i).1⟩ : formSpace v hv)

private theorem block_toL2 {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (hv : AEStronglyMeasurable v μcell) (E : Eigenbasis L v κ) (s : Finset ℕ)
    (z : ℕ → ℂ) : formToL2 v hv (rawBlock hv E s z) = block E s z := by
  unfold rawBlock block
  simp only [map_sum,map_smul,hilbertBasis_apply]
  rfl

private theorem finite_resolvent_weak {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (hv : AEStronglyMeasurable v μcell) (E : Eigenbasis L v κ)
    (S : ℝ) (hgap : ∀ i, 1 ≤ E.ε i + S) (s : Finset ℕ) (z : ℕ → ℂ) :
    ∃ f : Cell → ℂ, ∃ hf : MemH1 f, hf.1.toLp f = spectralResolvent E S hgap (block E s z) ∧
      ∀ g : Cell → ℂ, ∀ hg : FormDom v g,
        form L v κ f g + (S : ℂ)*inner2 f g = inner ℂ (block E s z) (hg.1.1.toLp g) := by
  let d (i : ℕ) : ℝ := (E.ε i + S)⁻¹
  let p (i : ℕ) : formSpace v hv := ⟨E.φ i, (E.eigen i).1⟩
  let u := rawBlock hv E s (fun i => z i * d i)
  refine ⟨u,u.property.1,?_,?_⟩
  · change formToL2 v hv u = _
    rw [block_toL2]
    simp only [block,map_sum,map_smul,spectralResolvent_basis,smul_smul,d]
  · intro g hg
    let t : formSpace v hv := ⟨g,hg⟩
    let q := formMap L v κ hv + (S : ℂ) • formInner v hv
    have hq (f : formSpace v hv) : q f t = form L v κ f g + (S : ℂ)*inner2 f g := by
      change form L v κ f g + (S : ℂ)*formInner v hv f t = _
      rw [formInner_apply]
    rw [← hq u]
    change q (∑ i ∈ s, (z i * d i) • p i) t = _
    rw [map_sum,LinearMap.sum_apply]
    simp only [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, block, sum_inner,inner_smul_left]
    apply Finset.sum_congr rfl
    intro i _
    have hinner : inner ℂ (hilbertBasis E i) (hg.1.1.toLp g) = inner2 (E.φ i) g := by
      rw [hilbertBasis_apply]
      exact MeasurableEigen.inner_toLp_eq_inner2 (E.memL2 i) hg.1.1
    rw [hq (p i),hinner]
    change _ * (form L v κ (E.φ i) g + (S : ℂ) * inner2 (E.φ i) g) = _
    rw [(E.eigen i).2 _ hg, ← add_mul,← Complex.ofReal_add, map_mul,Complex.conj_ofReal]
    have hden : E.ε i + S ≠ 0 := by linarith [hgap i]
    have hc : (((E.ε i + S : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast hden
    dsimp only [d]
    rw [Complex.ofReal_inv]
    field_simp [hc]

private theorem energy_of_weak {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    {a S : ℝ} (ha : 0 < a) (hc : CoerciveShift L v κ a S) {x : H}
    {f : Cell → ℂ} (hf : MemH1 f)
    (hn : ‖hf.1.toLp f‖ ≤ ‖x‖)
    (hw : form L v κ f f + (S : ℂ)*inner2 f f = inner ℂ x (hf.1.toLp f))
    (hx : ‖x‖ ≤ 2) : fourierEnergy f ≤ 4/a := by
  have hb := hc f hf
  have he := congrArg Complex.re hw
  simp only [Complex.add_re,Complex.re_ofReal_mul] at he
  have hpos : 0 ≤ (inner2 f f).re := by
    rw [inner2_self_re hf.1]
    exact integral_nonneg fun _ => sq_nonneg _
  have hcs := (Complex.re_le_norm (inner ℂ x (hf.1.toLp f))).trans (norm_inner_le_norm _ _)
  have hp := mul_le_mul (a := ‖x‖) (c := ‖hf.1.toLp f‖) hx (hn.trans hx) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
  apply (le_div_iff₀ ha).2
  linarith

/-- If two Bloch forms with potentials and quasi-momenta of their own differ by little on a ball
of H¹, then the difference of their resolvents has small norm. -/
theorem spectralResolvent_sub_le {L : Lattice} {v w : Cell → ℝ} {κ η : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (F : Eigenbasis L w η)
    (hv : AEStronglyMeasurable v μcell) (hw : AEStronglyMeasurable w μcell)
    (hV : ∀ f : Cell → ℂ, MemH1 f → FormDom v f) (hW : ∀ f : Cell → ℂ, MemH1 f → FormDom w f)
    {a S δ : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ)
    (hE : CoerciveShift L v κ a S) (hF : CoerciveShift L w η a S)
    (hforms : ∀ f g : Cell → ℂ, MemH1 f → MemH1 g → fourierEnergy f ≤ 4/a → fourierEnergy g ≤ 4/a →
      ‖form L v κ f g - form L w η f g‖ ≤ δ) :
    ‖spectralResolvent E S (shifted_gap E ha.le hE) -
       spectralResolvent F S (shifted_gap F ha.le hF)‖ ≤ δ := by
  let R := spectralResolvent E S (shifted_gap E ha.le hE)
  let T := spectralResolvent F S (shifted_gap F ha.le hF)
  have hR (x : H) : ‖R x‖ ≤ ‖x‖ := by
    simpa using R.le_of_opNorm_le (spectralResolvent_norm_le E _ _) x
  have hT (y : H) : ‖T y‖ ≤ ‖y‖ := by
    simpa using T.le_of_opNorm_le (spectralResolvent_norm_le F _ _) y
  have hTs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (spectralResolvent_isSelfAdjoint F S (shifted_gap F ha.le hF))
  apply ContinuousLinearMap.opNorm_le_of_re_inner_le hδ
  intro x y hx hy
  let X (n : ℕ) := block E (Finset.range n) ((hilbertBasis E).repr x)
  let Y (n : ℕ) := block F (Finset.range n) ((hilbertBasis F).repr y)
  have hX : Tendsto X atTop (𝓝 x) := ((hilbertBasis E).hasSum_repr x).tendsto_sum_nat
  have hY : Tendsto Y atTop (𝓝 y) := ((hilbertBasis F).hasSum_repr y).tendsto_sum_nat
  have hXb : ∀ᶠ n in atTop, ‖X n‖ < 2 := hX.norm.eventually_lt_const (by linarith)
  have hYb : ∀ᶠ n in atTop, ‖Y n‖ < 2 := hY.norm.eventually_lt_const (by linarith)
  have ht : Tendsto (fun n => (inner ℂ ((R-T) (X n)) (Y n)).re) atTop
      (𝓝 ((inner ℂ ((R-T) x) y).re)) :=
    Complex.continuous_re.continuousAt.tendsto.comp (((R-T).continuous.continuousAt.tendsto.comp hX).inner hY)
  apply le_of_tendsto ht
  filter_upwards [hXb,hYb] with n hXn hYn
  obtain ⟨u,hu,huR,huq⟩ := finite_resolvent_weak hv E S (shifted_gap E ha.le hE)
    (Finset.range n) ((hilbertBasis E).repr x)
  obtain ⟨z,hz,hzT,hzq⟩ := finite_resolvent_weak hw F S (shifted_gap F ha.le hF)
    (Finset.range n) ((hilbertBasis F).repr y)
  change hu.1.toLp u = R (X n) at huR
  change hz.1.toLp z = T (Y n) at hzT
  have heu := energy_of_weak ha hE hu (huR ▸ hR (X n)) (huq u (hV u hu)) hXn.le
  have hez := energy_of_weak ha hF hz (hzT ▸ hT (Y n)) (hzq z (hW z hz)) hYn.le
  have heq := huq z (hV z hz)
  have heq' := congrArg (conj : ℂ → ℂ) (hzq u (hW u hu))
  have hc : conj (inner2 z u) = inner2 u z := by
    rw [← MeasurableEigen.inner_toLp_eq_inner2 hz.1 hu.1, ← MeasurableEigen.inner_toLp_eq_inner2 hu.1 hz.1,inner_conj_symm]
  simp only [map_add,map_mul,Complex.conj_ofReal,← form_conj L w η,hc,
    inner_conj_symm] at heq'
  change form L v κ u z + (S : ℂ)*inner2 u z = inner ℂ (X n) (hz.1.toLp z) at heq
  change form L w η u z + (S : ℂ)*inner2 u z = inner ℂ (hu.1.toLp u) (Y n) at heq'
  rw [huR] at heq'
  rw [hzT] at heq
  have hdiff : inner ℂ ((R-T) (X n)) (Y n) = form L w η u z - form L v κ u z := by
    rw [sub_apply,inner_sub_left]
    change inner ℂ (R (X n)) (Y n) - inner ℂ (T (X n)) (Y n) = _
    have hs : inner ℂ (T (X n)) (Y n) = inner ℂ (X n) (T (Y n)) := hTs _ _
    rw [hs,← heq',← heq]
    ring
  rw [hdiff]
  exact (Complex.re_le_norm _).trans ((norm_sub_rev _ _).le.trans (hforms u z hu hz heu hez))

private theorem energy_real_smul {f : Cell → ℂ} (t : ℝ) :
    fourierEnergy ((t : ℂ) • f) = t^2 * fourierEnergy f := by
  unfold fourierEnergy
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [coeff_smul,norm_mul,Complex.norm_real, Real.norm_eq_abs,mul_pow,sq_abs]
  ring

/-- Transfer a uniform comparison from the unit Fourier energy ball to any
fixed positive squared radius, preserving the same fibre and potentials. -/
theorem form_sub_le_on_ball {L : Lattice} {v w : Cell → ℝ} {κ η : Fin 3 → ℝ}
    {B δ : ℝ} (hB : 0 < B)
    (h : ∀ f g : Cell → ℂ, MemH1 f → MemH1 g → fourierEnergy f ≤ 1 → fourierEnergy g ≤ 1 →
      ‖form L v κ f g - form L w η f g‖ ≤ δ) :
    ∀ f g : Cell → ℂ, MemH1 f → MemH1 g → fourierEnergy f ≤ B → fourierEnergy g ≤ B →
      ‖form L v κ f g - form L w η f g‖ ≤ B * δ := by
  intro f g hf hg hfB hgB
  let t := (Real.sqrt B)⁻¹
  have ht : 0 < t := inv_pos.mpr (Real.sqrt_pos.mpr hB)
  have hsq : t^2 = B⁻¹ := by dsimp [t]; rw [inv_pow,Real.sq_sqrt hB.le]
  have small {u : Cell → ℂ} (hu : MemH1 u) (huB : fourierEnergy u ≤ B) :
      fourierEnergy ((t : ℂ) • u) ≤ 1 := by
    rw [energy_real_smul,hsq]
    simpa [hB.ne'] using mul_le_mul_of_nonneg_left huB (inv_nonneg.mpr hB.le)
  have hs := h _ _ (memH1_smul hf _) (memH1_smul hg _) (small hf hfB) (small hg hgB)
  have hid (V : Cell → ℝ) (k : Fin 3 → ℝ) :
      form L V k ((t : ℂ) • f) ((t : ℂ) • g) = ((t^2 : ℝ) : ℂ)* form L V k f g := by
    rw [form_smul_left L V k hf (memH1_smul hg _) _,form_smul_right L V k hf hg _,
      Complex.conj_ofReal,Complex.ofReal_pow]
    ring
  rw [hid,hid,← mul_sub, norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),hsq] at hs
  have hb := mul_le_mul_of_nonneg_left hs hB.le
  simpa [← mul_assoc,hB.ne'] using hb

end ThermalCrystals.SpectralLimit
