module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Termwise integration of an exponential series
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace ThermalCrystals.Ground

private theorem complexExp_hasSum_terms (z : ℂ) :
    HasSum (fun n : ℕ => z ^ n / (n.factorial : ℂ)) (Complex.exp z) := by
  rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  exact (NormedSpace.expSeries_div_summable z).hasSum

private theorem realExp_hasSum_terms (r : ℝ) :
    HasSum (fun n : ℕ => r ^ n / (n.factorial : ℝ)) (Real.exp r) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact (NormedSpace.expSeries_div_summable r).hasSum

private theorem expTerm_norm_hasSum (a z : ℂ) :
    HasSum (fun n : ℕ => ‖a * (z ^ n / (n.factorial : ℂ))‖) (‖a‖ * Real.exp ‖z‖) := by
  refine ((realExp_hasSum_terms ‖z‖).mul_left ‖a‖).congr_fun (fun n => ?_)
  simp only [norm_mul, norm_div, norm_pow, norm_natCast]

private theorem expTerm_enorm_tsum (a z : ℂ) :
    (∑' n : ℕ, ‖a * (z ^ n / (n.factorial : ℂ))‖ₑ) =
      ENNReal.ofReal (‖a‖ * Real.exp ‖z‖) := by
  have hs := expTerm_norm_hasSum a z
  simp_rw [← ofReal_norm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hs.summable, hs.tsum_eq]

/-- An absolute exponential moment allows termwise integration of the complex exponential series. -/
theorem integral_mul_exp_eq_tsum
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {a z : α → ℂ}
    (ha : AEStronglyMeasurable a μ) (hz : AEStronglyMeasurable z μ)
    (hdom : Integrable (fun x => ‖a x‖ * Real.exp ‖z x‖) μ) :
    (∫ x, a x * Complex.exp (z x) ∂μ) =
      ∑' n : ℕ, ∫ x, a x * (z x ^ n / (n.factorial : ℂ)) ∂μ := by
  let T (n : ℕ) (x : α) := a x * (z x ^ n / (n.factorial : ℂ))
  have ht (n : ℕ) : AEStronglyMeasurable (T n) μ := by
    have hc : AEStronglyMeasurable (fun _ : α => (n.factorial : ℂ)⁻¹) μ :=
      aestronglyMeasurable_const
    have hT : T n = a * (z ^ n * fun _ => (n.factorial : ℂ)⁻¹) := by
      funext x
      simp [T, div_eq_mul_inv]
    rw [hT]
    exact ha.mul ((hz.pow n).mul hc)
  have hsum (x : α) : (∑' n, T n x) = a x * Complex.exp (z x) :=
    ((complexExp_hasSum_terms (z x)).mul_left (a x)).tsum_eq
  have hfinite : (∑' n : ℕ, ∫⁻ x, ‖T n x‖ₑ ∂μ) < ∞ := by
    rw [← lintegral_tsum (fun n => (ht n).aemeasurable.eNorm)]
    exact (calc
      (∫⁻ x, ∑' n : ℕ, ‖T n x‖ₑ ∂μ) = ∫⁻ x, ENNReal.ofReal (‖a x‖ * Real.exp ‖z x‖) ∂μ :=
        lintegral_congr (fun x => expTerm_enorm_tsum (a x) (z x))
      _ < ∞ := hdom.lintegral_lt_top)
  calc
    _ = ∫ x, ∑' n, T n x ∂μ := integral_congr_ae (ae_of_all _ fun x => (hsum x).symm)
    _ = _ := integral_tsum ht hfinite.ne

end ThermalCrystals.Ground
