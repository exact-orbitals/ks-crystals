import Common.Analysis.HoffmannOstenhof.Analysis

/-! # Shared analysis lemmas: HoffmannOstenhof.ConfigGradient

Declarations used by more than one library. Their names keep the namespace in which
they were first stated. -/

open MeasureTheory Filter Set Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace ContDiff Convolution

noncomputable section

namespace CoulombSystems.HoffmannOstenhof.ConfigAnalysis

open RealAnalysis.C2WeakGradient

/-- Quadratic Jensen inequality for a normalized nonnegative weight, as a
specialization of the proved weighted Fisher inequality. -/
theorem norm_integral_sq_le
    {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : α → ℝ} {g : α → E}
    (hw : Integrable w μ) (hw1 : (∫ x, w x ∂μ) = 1) (hwn : ∀ x, 0 ≤ w x)
    (hgw : Integrable (fun x => w x • g x) μ)
    (hg2 : Integrable (fun x => w x * ‖g x‖ ^ 2) μ) :
    ‖∫ x, w x • g x ∂μ‖ ^ 2 ≤ ∫ x, w x * ‖g x‖ ^ 2 ∂μ := by
  have htw : Integrable (fun x => w x • ((2 : ℝ) • g x)) μ := by
    have hi := hgw.smul (2 : ℝ)
    change Integrable (fun x => (2 : ℝ) • (w x • g x)) μ at hi
    simpa only [smul_smul, mul_comm] using hi
  have h := weighted_fisher_bound hwn (fun _ => zero_le_one) (fun x => sq_nonneg ‖g x‖)
    (by simpa only [mul_one] using hw) hg2 htw
    (Eventually.of_forall fun x => by simp [norm_smul, mul_pow]; ring_nf; rfl)
  have heq : (fun x => w x • ((2 : ℝ) • g x)) = fun x => (2 : ℝ) • (w x • g x) := by
    funext x
    simp only [smul_smul, mul_comm]
  rw [heq, integral_smul, norm_smul] at h
  simp only [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_pow, mul_one, hw1] at h
  nlinarith


end CoulombSystems.HoffmannOstenhof.ConfigAnalysis
