module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Integrated Parseval identity
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace ThermalCrystals.Ground

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ι : Type*}

/-- Parseval for the real and imaginary parts of complex Hilbert coordinates. -/
theorem hilbertParseval_real_imag (b : HilbertBasis ι ℂ H) (u : H) :
    ENNReal.ofReal (‖u‖ ^ 2) =
      ∑' i, (ENNReal.ofReal ((⟪b i, u⟫_ℂ).re ^ 2) +
        ENNReal.ofReal ((⟪b i, u⟫_ℂ).im ^ 2)) := by
  have hs : HasSum (fun i => ‖⟪b i, u⟫_ℂ‖ ^ 2) (‖u‖ ^ 2) := by
    have htwo : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, b.repr_apply_apply,
      LinearIsometryEquiv.norm_map] using lp.hasSum_norm htwo (b.repr u)
  calc
    _ = ∑' i, ENNReal.ofReal (‖⟪b i, u⟫_ℂ‖ ^ 2) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs.summable, hs.tsum_eq]
    _ = _ := by
      apply tsum_congr
      intro i
      let z : ℂ := ⟪b i, u⟫_ℂ
      have hz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        ring
      change ENNReal.ofReal (‖z‖ ^ 2) = ENNReal.ofReal (z.re ^ 2) + ENNReal.ofReal (z.im ^ 2)
      rw [hz, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [Countable ι]

/-- The squared norm of a measurable Hilbert-valued field integrates to the sum of the squared real
and imaginary coordinates. -/
theorem lintegral_hilbertParseval (b : HilbertBasis ι ℂ H) {F : α → H}
    (hF : AEStronglyMeasurable F μ) :
    (∫⁻ x, ENNReal.ofReal (‖F x‖ ^ 2) ∂μ) =
      ∑' i, ((∫⁻ x, ENNReal.ofReal ((⟪b i, F x⟫_ℂ).re ^ 2) ∂μ) +
        ∫⁻ x, ENNReal.ofReal ((⟪b i, F x⟫_ℂ).im ^ 2) ∂μ) := by
  let R (i : ι) (x : α) := ENNReal.ofReal ((⟪b i, F x⟫_ℂ).re ^ 2)
  let I (i : ι) (x : α) := ENNReal.ofReal ((⟪b i, F x⟫_ℂ).im ^ 2)
  have hm (i : ι) : AEStronglyMeasurable (fun x => ⟪b i, F x⟫_ℂ) μ :=
    (innerSL ℂ (b i)).continuous.comp_aestronglyMeasurable hF
  have hr (i : ι) : AEMeasurable (R i) μ :=
    ((Complex.continuous_re.comp_aestronglyMeasurable (hm i)).aemeasurable.pow_const
      2).ennreal_ofReal
  have hi (i : ι) : AEMeasurable (I i) μ :=
    ((Complex.continuous_im.comp_aestronglyMeasurable (hm i)).aemeasurable.pow_const
      2).ennreal_ofReal
  calc
    _ = ∫⁻ x, ∑' i, (R i x + I i x) ∂μ :=
      lintegral_congr fun x => hilbertParseval_real_imag b (F x)
    _ = ∑' i, ∫⁻ x, (R i x + I i x) ∂μ := lintegral_tsum (fun i => (hr i).add (hi i))
    _ = _ := tsum_congr fun i => lintegral_add_left' (hr i) (I i)

end ThermalCrystals.Ground
