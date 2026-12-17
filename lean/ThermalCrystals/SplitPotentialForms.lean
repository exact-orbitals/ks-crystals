import ThermalCrystals.ResidualFormPairing

/-!
# Full form differences on one Bloch subsequence

The actual potential is decomposed into a strongly convergent
L^(p₀) singular part and a weakly convergent L^r residual. The same physical
test product occurs in both integrals, with its two different Hölder exponents.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal ComplexConjugate
noncomputable section
namespace ThermalCrystals.Passage

private lemma cell_integral_smul_le {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q]
    {v : Cell → ℝ} {h : Cell → ℂ} (hv : MemLp v p μcell) (hh : MemLp h q μcell) :
    ‖∫ x, v x • h x ∂μcell‖ ≤ (eLpNorm v p μcell).toReal * (eLpNorm h q μcell).toReal := by
  have hbound : ‖∫ x, v x • h x ∂μcell‖ₑ ≤ eLpNorm v p μcell * eLpNorm h q μcell := by
    calc
      _ ≤ ∫⁻ x, ‖v x • h x‖ₑ ∂μcell := eNorm_integral_le_lintegral_eNorm _
      _ = eLpNorm (v • h) 1 μcell := (eLpNorm_one_eq_lintegral_eNorm
        (hv.aestronglyMeasurable.smul hh.aestronglyMeasurable)).symm
      _ ≤ _ := eLpNorm_smul_le_mul_eLpNorm hv.aestronglyMeasurable hh.aestronglyMeasurable
  simpa only [toReal_eNorm, ENNReal.toReal_mul] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top hv.eLpNorm_ne_top hh.eLpNorm_ne_top) hbound

/-- A strong potential difference is bounded with Hölder constant one on every fibre. -/
theorem norm_form_sub_le_holder {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q]
    (L : Lattice) (κ : Fin 3 → ℝ) {v w : Cell → ℝ} {f g : Cell → ℂ}
    (hv : MemLp v p μcell) (hw : MemLp w p μcell)
    (hfg : MemLp (fun x => conj (f x) * g x) q μcell) :
    ‖form L v κ f g - form L w κ f g‖ ≤
      (eLpNorm (fun x => v x - w x) p μcell).toReal *
      (eLpNorm (fun x => conj (f x) * g x) q μcell).toReal := by
  rw [form_sub_eq_residual_pairing L κ hv hw hfg]
  have heq : (∫ x, (v x - w x) • (hfg.toLp (fun y => conj (f y) * g y)) x ∂μcell) =
      ∫ x, (v x - w x) • (conj (f x) * g x) ∂μcell := by
    refine integral_congr_ae ?_
    filter_upwards [hfg.coeFn_toLp] with x hx
    rw [hx]
  rw [heq]
  exact cell_integral_smul_le (hv.sub hw) hfg

private lemma form_add_potentials {p q r t : ℝ≥0∞}
    [ENNReal.HolderConjugate p q] [ENNReal.HolderConjugate r t]
    (L : Lattice) (κ : Fin 3 → ℝ) {a b : Cell → ℝ} {f g : Cell → ℂ}
    (ha : MemLp a p μcell) (hb : MemLp b r μcell)
    (hq : MemLp (fun x => conj (f x) * g x) q μcell)
    (ht : MemLp (fun x => conj (f x) * g x) t μcell) :
    form L (fun x => a x + b x) κ f g =
      form L a κ f g + form L b κ f g - kinForm L κ f g := by
  have hia : Integrable (fun x => (a x : ℂ) * (conj (f x) * g x)) μcell :=
    memLp_one_iff_integrable.mp (ha.smul hq)
  have hib : Integrable (fun x => (b x : ℂ) * (conj (f x) * g x)) μcell :=
    memLp_one_iff_integrable.mp (hb.smul ht)
  simp only [form, Complex.ofReal_add, add_mul, integral_add hia hib]
  abel

/-- The form of the entire potential converges on all fibres and all pairs satisfying
the two product bounds from the proof. The singular and residual components use
the same original diagonal index, including in the two actual Bloch forms. -/
theorem eventually_form_sub_lt_of_split_potential
    {p q r t : ℝ≥0∞} [ENNReal.HolderConjugate p q] [ENNReal.HolderConjugate r t]
    [Fact (1 ≤ r)] [Fact (1 ≤ t)]
    {a b : ℕ → Cell → ℝ} {a₀ b₀ : Cell → ℝ} {φ : ℕ → ℕ} {C D : ℝ}
    (ha : ∀ j, MemLp (a j) p μcell) (ha₀ : MemLp a₀ p μcell)
    (hstrong : Tendsto (fun j => eLpNorm (fun x => a (φ j) x - a₀ x) p μcell) atTop (𝓝 0))
    (hb : ∀ j, MemLp (b j) r μcell) (hb₀ : MemLp b₀ r μcell)
    (hC : ∀ j, eLpNorm (b j) r μcell ≤ ENNReal.ofReal C)
    (hC₀ : eLpNorm b₀ r μcell ≤ ENNReal.ofReal C)
    (hweak : ∀ h : Cell → ℝ, MemLp h t μcell →
      Tendsto (fun j => ∫ x, b (φ j) x * h x ∂μcell) atTop (𝓝 (∫ x, b₀ x * h x ∂μcell)))
    (S : Set (Lp ℂ t μcell)) (hS : IsCompact S) (L : Lattice) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (κ : Fin 3 → ℝ) (f g : Cell → ℂ),
      MemLp (fun x => conj (f x) * g x) q μcell →
      (eLpNorm (fun x => conj (f x) * g x) q μcell).toReal ≤ D →
      ∀ (ht : MemLp (fun x => conj (f x) * g x) t μcell),
        ht.toLp (fun x => conj (f x) * g x) ∈ S →
        ‖form L (fun x => a (φ j) x + b (φ j) x) κ f g -
          form L (fun x => a₀ x + b₀ x) κ f g‖ < ε := by
  have hlim : Tendsto (fun j => (eLpNorm (fun x => a (φ j) x - a₀ x) p μcell).toReal * D)
      atTop (𝓝 0) := by
    simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hstrong).mul_const D
  have hpos : 0 < ε / 2 := half_pos hε
  filter_upwards [(tendsto_order.mp hlim).2 (ε / 2) hpos,
    eventually_form_sub_lt_of_compact_products hb hb₀ hC hC₀ hweak S hS L hpos] with
    j hjA hjB κ f g hq hD ht hmem
  have hs := (norm_form_sub_le_holder L κ (ha (φ j)) ha₀ hq).trans_lt
    ((mul_le_mul_of_nonneg_left hD ENNReal.toReal_nonneg).trans_lt hjA)
  have hb' := hjB κ f g ht hmem
  rw [form_add_potentials L κ (ha _) (hb _) hq ht,
    form_add_potentials L κ ha₀ hb₀ hq ht,
    show ∀ A B c d k : ℂ, (A + B - k) - (c + d - k) = (A - c) + (B - d) by intros; ring]
  exact (norm_add_le _ _).trans_lt (by linarith)

end ThermalCrystals.Passage
