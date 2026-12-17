import ThermalCrystals.SplitPotentialForms
import ThermalCrystals.PassageDiagonal
import ThermalCrystals.InverseProductExponents

/-!
# Convergence of the chosen grid forms on the Fourier H¹ unit ball

The grid quasi-momentum never enters
the product estimates. The energy is measured on the unit Haar cell, as in
`rellich`. The grid eigenbases and the limiting potential accompany the same
subsequence on which the full sesquilinear form differences converge.
-/

open MeasureTheory Filter Topology Set
open scoped ComplexConjugate ENNReal
noncomputable section
namespace ThermalCrystals.Passage

private theorem toLp_mem_fourierBall {q : ℝ≥0∞} {f : Cell → ℂ} {C : ℝ}
    (hf : MemH1 f) (h : fourierEnergy f ≤ C) (hq : MemLp f q μcell) :
    hq.toLp f ∈ fourierBall q C := by
  have he := hq.coeFn_toLp
  have hc n := coeff_congr_ae he n
  refine ⟨⟨hf.1.ae_eq he.symm, ?_⟩, ?_⟩
  · simpa only [hc] using hf.2
  · simpa only [fourierEnergy, hc] using h

/-- Place the raw conjugate product of two H¹ functions in the precise compact
set of the Hölder pairing, keeping its a.e. representative. -/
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

/-- Strong singular convergence and weak residual convergence of the same sequence
imply convergence of actual fibre forms on the whole H¹ energy unit ball. Both
exponents only need to exceed the strict three-dimensional threshold. -/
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
    residual_holder_ofReal ((Real.holderConjugate_iff_eq_conjExponent (show 1 < p by linarith)).mpr rfl)
  let : ENNReal.HolderConjugate (ENNReal.ofReal r) (ENNReal.ofReal (r / (r-1))) :=
    residual_holder_ofReal ((Real.holderConjugate_iff_eq_conjExponent (show 1 < r by linarith)).mpr rfl)
  obtain ⟨D, hD⟩ := (isCompact_formProducts_dual hp 1).isBounded.exists_norm_le
  have ht := eventually_form_sub_lt_of_split_potential (q := productTestExponent p)
    (t := productTestExponent r) (φ := id) (D := D) ha ha₀ hstrong hb hb₀ hC hC₀
    hweak _ (isCompact_formProducts_dual hr 1) L hε
  filter_upwards [ht] with j hj κ f g hf hg hF hG
  obtain ⟨hs, hSmem⟩ := raw_product_mem_formProducts hp hf hg hF hG
  obtain ⟨ht', hTmem⟩ := raw_product_mem_formProducts hr hf hg hF hG
  exact hj κ f g hs (by simpa only [Lp.norm_toLp] using hD _ hSmem) ht' hTmem

/-- The grid-potential and eigenbasis witnesses remain synchronized with the limit
of the complete potentials in H¹→H⁻¹ form norm, uniformly in quasi-momentum.
The exact finite-grid density identity on the unit Haar cell survives the extraction. -/
theorem diagonal_grid_form_convergence {L : Lattice} {β p C : ℝ} {ρ : Cell → ℝ}
    (hp : 3 / 2 < p) (hρ : R1Target L p ρ) (A : SmoothApprox L p ρ)
    (G : ℕ → ℕ) (hG : ∀ j, 0 < G j) (hGlim : Tendsto G atTop atTop)
    (hgrid : ∀ j, ∀ n : ℕ, 0 < n → ∃ v : Cell → ℝ, Kato L v ∧
      Nonempty (GridFDRep L β 0 v (A.ρs j) n) ∧
      eLpNorm (fun x => v x - A.gs j x / (4 * A.ρs j x)) (residExp p) μcell ≤
        ENNReal.ofReal C) :
    ∃ (φ : ℕ → ℕ) (v : ℕ → Cell → ℝ) (b : Cell → ℝ)
      (E : ∀ j, GridFDRep L β 0 (v j) (A.ρs (φ j)) (G (φ j))),
      StrictMono φ ∧ Tendsto (G ∘ φ) atTop atTop ∧
      (∀ᵐ x ∂μcell, ∀ j, L.vol * A.ρs (φ j) x =
        ((G (φ j) : ℝ) ^ 3)⁻¹ * ∑ i : Fin 3 → Fin (G (φ j)),
          fibreDensity β 0 ((E j).E (gridPoint (G (φ j)) i)) x) ∧
      (∀ j, Kato L (v j)) ∧
      (∀ j, eLpNorm (v j) (ENNReal.ofReal (p0 p)) μcell ≤
        ENNReal.ofReal (4 * A.m)⁻¹ * ENNReal.ofReal A.K + ENNReal.ofReal C) ∧
      MemLp b (residExp p) μcell ∧ eLpNorm b (residExp p) μcell ≤ ENNReal.ofReal C ∧
      Kato L (fun x => A.g x / (4 * ρ x) + b x) ∧
      eLpNorm (fun x => A.g x / (4 * ρ x) + b x) (ENNReal.ofReal (p0 p)) μcell ≤
        ENNReal.ofReal (4 * A.m)⁻¹ * ENNReal.ofReal A.K + ENNReal.ofReal C ∧
      ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ (κ : Fin 3 → ℝ) (f g : Cell → ℂ),
        MemH1 f → MemH1 g → fourierEnergy f ≤ 1 → fourierEnergy g ≤ 1 →
        ‖form L (v j) κ f g - form L (fun x => A.g x / (4 * ρ x) + b x) κ f g‖ < ε := by
  obtain ⟨φ,v,b,E,hφ,hφG,hden,hvK,hvN,hR,hb,hbN,hweak,hstrong,hK,hN⟩ :=
    diagonal_grid_witnesses hp hρ A G hG hGlim hgrid
  refine ⟨φ,v,b,E,hφ,hφG,hden,hvK,hvN,hb,hbN,hK,hN,?_⟩
  intro ε hε
  let s j x := A.gs (φ j) x / (4 * A.ρs (φ j) x)
  let s₀ x := A.g x / (4 * ρ x)
  let b' j x := v j x - s j x
  have hsf : ENNReal.ofReal (4 * A.m)⁻¹ * ENNReal.ofReal A.K < ∞ := by finiteness
  have hs j : MemLp (s j) (ENNReal.ofReal (p0 p)) μcell :=
    (A.singular_norm_le hp _).trans_lt hsf
  have hs₀ : MemLp s₀ (ENNReal.ofReal (p0 p)) μcell :=
    (A.singular_limit_norm_le hρ hp).trans_lt hsf
  have hb' j : MemLp (b' j) (residExp p) μcell := (hR j).trans_lt ENNReal.ofReal_lt_top
  have hr := (p0_gt_three_halves hp).trans (residual_exponent_gt_p0 hp)
  have ht := eventually_form_sub_lt_on_h1_ball (p0_gt_three_halves hp) hr hs hs₀ hstrong hb' hb
    hR hbN hweak L hε
  simpa only [s, s₀, b', add_sub_cancel] using ht

end ThermalCrystals.Passage
