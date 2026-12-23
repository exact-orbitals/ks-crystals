module

public import ThermalCrystals.SpectralLimitCompactness
public import Mathlib.MeasureTheory.Function.Holder

/-!
# Weakly convergent potentials converge uniformly on compact sets of test functions

If `b_j` tends weakly to `b₀` in `Lᵖ`, then the Bloch forms with these potentials converge
uniformly on the pairs of functions whose products lie in a compact subset of `L^q`. -/

open MeasureTheory Filter Topology Set
open scoped ENNReal ComplexConjugate

@[expose] public noncomputable section

namespace ThermalCrystals.SpectralLimit

section
variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]

/-- The integral of the product of a real function in `Lᵖ` and a complex function in `L^q`. -/
private def cellPairing :
    Lp ℝ p μcell →L[ℝ] Lp ℂ q μcell →L[ℝ] ℂ :=
  (ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)).lpPairing μcell p q

private lemma cellPairing_toLp {w : Cell → ℝ} (hw : MemLp w p μcell)
    (h : Lp ℂ q μcell) :
    cellPairing (hw.toLp w) h = ∫ x, w x • h x ∂μcell := by
  rw [cellPairing, ContinuousLinearMap.lpPairing_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hw.coeFn_toLp] with x hx
  rw [ContinuousLinearMap.lsmul_apply, hx]

omit [Fact (1 ≤ p)] [Fact (1 ≤ q)] in
private lemma integral_smul_re_im {w : Cell → ℝ} (hw : MemLp w p μcell)
    (h : Lp ℂ q μcell) :
    ((∫ x, w x * (h x).re ∂μcell : ℝ) : ℂ) +
      ((∫ x, w x * (h x).im ∂μcell : ℝ) : ℂ) * Complex.I =
      ∫ x, w x • h x ∂μcell := by
  have hi : Integrable (fun x => w x • h x) μcell :=
    memLp_one_iff_integrable.mp (hw.smul (Lp.memLp h))
  simpa only [RCLike.smul_re, RCLike.smul_im, RCLike.re_to_complex, RCLike.im_to_complex,
    RCLike.I_to_complex, RCLike.ofReal_eq_complex_ofReal] using integral_re_add_im hi

omit [Fact (1 ≤ p)] [Fact (1 ≤ q)] in
/-- Weak convergence against real functions implies convergence against complex functions. -/
theorem tendsto_complex_residual_pairing {b : ℕ → Cell → ℝ} {φ : ℕ → ℕ} {b₀ : Cell → ℝ}
    (hb : ∀ j, MemLp (b j) p μcell) (hb₀ : MemLp b₀ p μcell)
    (hweak : ∀ h : Cell → ℝ, MemLp h q μcell →
      Tendsto (fun j => ∫ x, b (φ j) x * h x ∂μcell) atTop (𝓝 (∫ x, b₀ x * h x ∂μcell)))
    (h : Lp ℂ q μcell) :
    Tendsto (fun j => ∫ x, b (φ j) x • h x ∂μcell) atTop (𝓝 (∫ x, b₀ x • h x ∂μcell)) := by
  have hre := hweak _ (Complex.reCLM.comp_memLp h)
  have him := hweak _ (Complex.imCLM.comp_memLp h)
  have ht := (Complex.continuous_ofReal.continuousAt.tendsto.comp hre).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp him).mul_const Complex.I)
  simpa only [Function.comp_def, Complex.reCLM_apply, Complex.imCLM_apply,
    integral_smul_re_im (hb _), integral_smul_re_im hb₀] using ht

/-- The integrals of a weakly convergent bounded sequence in `Lᵖ` converge uniformly on every
compact subset of `L^q`. -/
theorem tendstoUniformlyOn_residual_form_pairing {b : ℕ → Cell → ℝ} {φ : ℕ → ℕ}
    {b₀ : Cell → ℝ} {C : ℝ} (hb : ∀ j, MemLp (b j) p μcell) (hb₀ : MemLp b₀ p μcell)
    (hC : ∀ j, eLpNorm (b j) p μcell ≤ ENNReal.ofReal C)
    (hC₀ : eLpNorm b₀ p μcell ≤ ENNReal.ofReal C)
    (hweak : ∀ h : Cell → ℝ, MemLp h q μcell →
      Tendsto (fun j => ∫ x, b (φ j) x * h x ∂μcell) atTop (𝓝 (∫ x, b₀ x * h x ∂μcell)))
    (S : Set (Lp ℂ q μcell)) (hS : IsCompact S) :
    TendstoUniformlyOn (fun j (h : Lp ℂ q μcell) =>
      ∫ x, (b (φ j) x - b₀ x) • h x ∂μcell) (fun _ => 0) atTop S := by
  let P : Lp ℝ p μcell →L[ℝ] Lp ℂ q μcell →L[ℝ] ℂ := cellPairing
  let T (j : ℕ) := P ((hb (φ j)).toLp (b (φ j)) - hb₀.toLp b₀)
  have hnorm {w : Cell → ℝ} (hw : MemLp w p μcell)
      (h : eLpNorm w p μcell ≤ ENNReal.ofReal C) : ‖hw.toLp w‖ ≤ max C 0 := by
    rw [Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal (le_max_right _ _)
      (h.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  have hbound (j : ℕ) : ‖T j‖ ≤ ‖P‖ * (max C 0 + max C 0) := by
    refine (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (norm_sub_le _ _).trans (add_le_add (hnorm _ (hC _)) (hnorm _ hC₀))
  have heval (j : ℕ) (h : Lp ℂ q μcell) :
      T j h = (∫ x, b (φ j) x • h x ∂μcell) - ∫ x, b₀ x • h x ∂μcell := by
    simp only [T, P, map_sub, sub_apply, cellPairing_toLp]
  have hpoint (h : Lp ℂ q μcell) : Tendsto (fun j => T j h) atTop (𝓝 0) := by
    simp_rw [heval]
    simpa only [sub_self] using
      (tendsto_complex_residual_pairing hb hb₀ hweak h).sub_const (∫ x, b₀ x • h x ∂μcell)
  have heq (j : ℕ) (h : Lp ℂ q μcell) :
      T j h = ∫ x, (b (φ j) x - b₀ x) • h x ∂μcell := by
    have hi (w : Cell → ℝ) (hw : MemLp w p μcell) : Integrable (fun x => w x • h x) μcell :=
      memLp_one_iff_integrable.mp (hw.smul (Lp.memLp h))
    rw [heval, ← integral_sub (hi _ (hb (φ j))) (hi _ hb₀)]
    simp only [sub_smul]
  simpa only [heq] using uniform_on_compact_of_pointwise T (by positivity) hbound hpoint hS

omit [Fact (1 ≤ p)] [Fact (1 ≤ q)] in
/-- The difference of two Bloch forms with the same quasi-momentum is the integral of the
difference of the potentials. -/
theorem form_sub_eq_residual_pairing (L : Lattice) (κ : Fin 3 → ℝ)
    {v w : Cell → ℝ} {f g : Cell → ℂ} (hv : MemLp v p μcell) (hw : MemLp w p μcell)
    (hfg : MemLp (fun x => conj (f x) * g x) q μcell) :
    form L v κ f g - form L w κ f g =
      ∫ x, (v x - w x) • (hfg.toLp (fun y => conj (f y) * g y)) x ∂μcell := by
  have hi (a : Cell → ℝ) (ha : MemLp a p μcell) :
      Integrable (fun x => (a x : ℂ) * (conj (f x) * g x)) μcell :=
    memLp_one_iff_integrable.mp (ha.smul hfg)
  rw [form, form, add_sub_add_left_eq_sub, ← integral_sub (hi v hv) (hi w hw)]
  refine integral_congr_ae ?_
  filter_upwards [hfg.coeFn_toLp] with x hx
  simp only [hx, Complex.real_smul, Complex.ofReal_sub, sub_mul]

/-- For large `j`, the Bloch forms with potentials `b_j` and `b₀` differ by less than `ε`, at
every quasi-momentum and for every pair of functions with `f̄ g` in a given compact set. -/
theorem eventually_form_sub_lt_of_compact_products {b : ℕ → Cell → ℝ} {φ : ℕ → ℕ}
    {b₀ : Cell → ℝ} {C : ℝ} (hb : ∀ j, MemLp (b j) p μcell) (hb₀ : MemLp b₀ p μcell)
    (hC : ∀ j, eLpNorm (b j) p μcell ≤ ENNReal.ofReal C)
    (hC₀ : eLpNorm b₀ p μcell ≤ ENNReal.ofReal C)
    (hweak : ∀ h : Cell → ℝ, MemLp h q μcell →
      Tendsto (fun j => ∫ x, b (φ j) x * h x ∂μcell) atTop (𝓝 (∫ x, b₀ x * h x ∂μcell)))
    (S : Set (Lp ℂ q μcell)) (hS : IsCompact S) (L : Lattice) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (κ : Fin 3 → ℝ) (f g : Cell → ℂ)
      (hfg : MemLp (fun x => conj (f x) * g x) q μcell),
      hfg.toLp (fun x => conj (f x) * g x) ∈ S →
      ‖form L (b (φ j)) κ f g - form L b₀ κ f g‖ < ε := by
  have ht := tendstoUniformlyOn_residual_form_pairing hb hb₀ hC hC₀ hweak S hS
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht ε hε] with j hj κ f g hfg hmem
  rw [form_sub_eq_residual_pairing L κ (hb _) hb₀ hfg]
  simpa only [dist_zero_left] using hj _ hmem

end
end ThermalCrystals.SpectralLimit
