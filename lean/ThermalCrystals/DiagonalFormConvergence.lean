module

public import ThermalCrystals.SplitPotentialForms
public import ThermalCrystals.InverseProductExponents

/-! Convergence of the Bloch forms, uniform on the unit ball of `H¹` and in the quasimomentum. One
part of the potentials converges in norm, the other weakly. Products of two functions in the unit
ball of `H¹` lie in a compact set, on which weak convergence is uniform. -/

open MeasureTheory Filter Topology Set
open scoped ComplexConjugate ENNReal
@[expose] public noncomputable section
namespace ThermalCrystals.SpectralLimit

private theorem toLp_mem_fourierBall {q : ℝ≥0∞} {f : Cell → ℂ} {C : ℝ}
    (hf : MemH1 f) (h : fourierEnergy f ≤ C) (hq : MemLp f q μcell) :
    hq.toLp f ∈ fourierBall q C := by
  have he := hq.coeFn_toLp
  have hc n := coeff_congr_ae he n
  refine ⟨⟨hf.1.ae_eq he.symm, ?_⟩, ?_⟩
  · simpa only [hc] using hf.2
  · simpa only [fourierEnergy, hc] using h

/-- The product `f̄ g` of two functions in a ball of `H¹` lies in the compact set of such
products. -/
theorem raw_product_mem_formProducts {r : ℝ} (hr : 3 / 2 < r) {C : ℝ}
    [ENNReal.HolderTriple (ENNReal.ofReal (2 * (r / (r - 1))))
      (ENNReal.ofReal (2 * (r / (r - 1)))) (ENNReal.ofReal (r / (r - 1)))]
    [Fact (1 ≤ ENNReal.ofReal (2 * (r / (r - 1))))] [Fact (1 ≤ ENNReal.ofReal (r / (r - 1)))]
    {f g : Cell → ℂ} (hf : MemH1 f) (hg : MemH1 g)
    (hF : fourierEnergy f ≤ C) (hG : fourierEnergy g ≤ C) :
    ∃ ht : MemLp (fun x => conj (f x) * g x) (ENNReal.ofReal (r / (r - 1))) μcell,
      ht.toLp _ ∈ formProducts (ENNReal.ofReal (2 * (r / (r - 1))))
        (ENNReal.ofReal (r / (r - 1))) C := by
  let q := ENNReal.ofReal (2 * (r / (r - 1)))
  let t := ENNReal.ofReal (r / (r - 1))
  obtain ⟨hq2, hq6⟩ := dual_factor_range hr
  have hqf := memLp_of_memH1_subcritical hq2 hq6 hf
  have hqg := memLp_of_memH1_subcritical hq2 hq6 hg
  let B := (ContinuousLinearMap.mul ℝ ℂ).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have ht : MemLp (fun x => conj (f x) * g x) t μcell := B.memLp_of_bilin t hqf hqg
  refine ⟨ht, ⟨(hqf.toLp f, hqg.toLp g),
    ⟨toLp_mem_fourierBall hf hF hqf, toLp_mem_fourierBall hg hG hqg⟩, ?_⟩⟩
  apply Lp.ext
  filter_upwards [B.coeFn_holder (r := t) (hqf.toLp f) (hqg.toLp g), hqf.coeFn_toLp,
    hqg.coeFn_toLp, ht.coeFn_toLp] with x hx hfx hgx htx
  change B.holder t (hqf.toLp f) (hqg.toLp g) x = _
  rw [hx, hfx, hgx, htx]
  rfl

/-- Let `aⱼ → a₀` in the norm of `Lᵖ` and `bⱼ → b₀` weakly in `Lʳ` with a common bound, where `p,
r > 3/2`. Then the forms with potentials `aⱼ + bⱼ` converge uniformly on the unit ball of `H¹` and
in the quasimomentum. -/
theorem eventually_form_sub_lt_on_h1_ball
    {p r C : ℝ} (hp : 3 / 2 < p) (hr : 3 / 2 < r)
    {a b : ℕ → Cell → ℝ} {a₀ b₀ : Cell → ℝ}
    (ha : ∀ j, MemLp (a j) (ENNReal.ofReal p) μcell) (ha₀ : MemLp a₀ (ENNReal.ofReal p) μcell)
    (hstrong : Tendsto (fun j => eLpNorm (fun x => a j x - a₀ x) (ENNReal.ofReal p) μcell)
      atTop (𝓝 0))
    (hb : ∀ j, MemLp (b j) (ENNReal.ofReal r) μcell) (hb₀ : MemLp b₀ (ENNReal.ofReal r) μcell)
    (hC : ∀ j, eLpNorm (b j) (ENNReal.ofReal r) μcell ≤ ENNReal.ofReal C)
    (hC₀ : eLpNorm b₀ (ENNReal.ofReal r) μcell ≤ ENNReal.ofReal C)
    (hweak : ∀ h : Cell → ℝ, MemLp h (ENNReal.ofReal (r / (r - 1))) μcell →
      Tendsto (fun j => ∫ x, b j x * h x ∂μcell) atTop (𝓝 (∫ x, b₀ x * h x ∂μcell)))
    (L : Lattice) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (κ : Fin 3 → ℝ) (f g : Cell → ℂ), MemH1 f → MemH1 g →
      fourierEnergy f ≤ 1 → fourierEnergy g ≤ 1 →
      ‖form L (fun x => a j x + b j x) κ f g - form L (fun x => a₀ x + b₀ x) κ f g‖ < ε := by
  obtain ⟨tp, fp, gp⟩ := dual_product_exponents hp
  obtain ⟨tr, fr, gr⟩ := dual_product_exponents hr
  let : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
  let : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal (p / (p-1))) :=
    Real.HolderConjugate.ennrealOfReal ((Real.holderConjugate_iff_eq_conjExponent (show 1 < p by linarith)).mpr rfl)
  let : ENNReal.HolderConjugate (ENNReal.ofReal r) (ENNReal.ofReal (r / (r-1))) :=
    Real.HolderConjugate.ennrealOfReal ((Real.holderConjugate_iff_eq_conjExponent (show 1 < r by linarith)).mpr rfl)
  obtain ⟨D, hD⟩ := (isCompact_formProducts_dual hp 1).isBounded.exists_norm_le
  have ht := eventually_form_sub_lt_of_split_potential (q := productTestExponent p)
    (t := productTestExponent r) (φ := id) (D := D) ha ha₀ hstrong hb hb₀ hC hC₀
    hweak _ (isCompact_formProducts_dual hr 1) L hε
  filter_upwards [ht] with j hj κ f g hf hg hF hG
  obtain ⟨hs, hSmem⟩ := raw_product_mem_formProducts hp hf hg hF hG
  obtain ⟨ht', hTmem⟩ := raw_product_mem_formProducts hr hf hg hF hG
  exact hj κ f g hs (by simpa only [Lp.norm_toLp] using hD _ hSmem) ht' hTmem

end ThermalCrystals.SpectralLimit
