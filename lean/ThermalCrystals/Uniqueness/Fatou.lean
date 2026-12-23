module

public import Mathlib

/-! Fatou's lemma for Bochner integrals of nonnegative functions. -/

open MeasureTheory Filter Set Topology
open scoped ENNReal
@[expose] public noncomputable section
namespace ThermalCrystals.Uniqueness

/-- If nonnegative integrable functions converge almost everywhere and their integrals are bounded
by `B`, then the limit is integrable with integral at most `B`. -/
theorem integrable_nonneg_ae_limit_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {u : ℕ → α → ℝ} {f : α → ℝ} {B : ℝ}
    (hi : ∀ n, Integrable (u n) μ) (hn : ∀ n x, 0 ≤ u n x)
    (hf : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (f x)))
    (hb : ∀ n, (∫ x, u n x ∂μ) ≤ B) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ B := by
  have hfm := aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hi n).1) hf
  have hfn : 0 ≤ᵐ[μ] f := hf.mono fun x hx => ge_of_tendsto' hx fun n => hn n x
  have he : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤
      liminf (fun n => ∫⁻ x, ENNReal.ofReal (u n x) ∂μ) atTop := by
    calc
      _ = ∫⁻ x, liminf (fun n => ENNReal.ofReal (u n x)) atTop ∂μ :=
        lintegral_congr_ae (hf.mono fun x hx => (ENNReal.tendsto_ofReal hx).liminf_eq.symm)
      _ ≤ _ := lintegral_liminf_le' fun n => (hi n).1.aemeasurable.ennreal_ofReal
  have hu : liminf (fun n => ∫⁻ x, ENNReal.ofReal (u n x) ∂μ) atTop ≤ ENNReal.ofReal B := by
    have hh := liminf_le_liminf (f := atTop) (Eventually.of_forall fun n => show
        (∫⁻ x, ENNReal.ofReal (u n x) ∂μ) ≤ ENNReal.ofReal B by
      rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (Eventually.of_forall (hn n))]
      exact ENNReal.ofReal_le_ofReal (hb n))
    simpa only [liminf_const] using hh
  have hfi : Integrable f μ := ⟨hfm,
    (hasFiniteIntegral_iff_ofReal hfn).mpr ((he.trans hu).trans_lt ENNReal.ofReal_lt_top)⟩
  have hB0 : 0 ≤ B := (integral_nonneg (hn 0)).trans (hb 0)
  have hh := he.trans hu
  rw [← ofReal_integral_eq_lintegral_ofReal hfi hfn] at hh
  exact ⟨hfi,(ENNReal.ofReal_le_ofReal_iff hB0).mp hh⟩
end ThermalCrystals.Uniqueness
