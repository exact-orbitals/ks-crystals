import ThermalCrystals.Ground.HarmonicTangent.Gaussian

noncomputable section
namespace ThermalCrystals.Ground.HarmonicTangent

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped Laplacian ContDiff Convolution InnerProductSpace ENNReal Topology

lemma gaussian_ball_bound_of_continuous {d : Space → ℝ} {ℓ : ℝ}
    (hd0 : ∀ x, 0 ≤ d x) (hdc : Continuous d)
    (hg : ∀ b > 0, (∫ x, Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) * d x) = b ^ (3 + 2 * ℓ))
    {R : ℝ} (hR : 0 < R) :
    (∫ x in Metric.closedBall 0 R, d x) ≤ Real.exp (1 / 2 : ℝ) * R ^ (3 + 2 * ℓ) := by
  let G := fun x => Real.exp (-‖x‖ ^ 2 / (2 * R ^ 2)) * d x
  have hGint : Integrable G := by
    by_contra hn
    have hz : (∫ x, G x) = 0 := integral_undef hn
    have hz' : R ^ (3 + 2 * ℓ) = 0 := by
      rw [← hg R hR]
      exact hz
    exact (Real.rpow_pos_of_pos hR _).ne' hz'
  have hleft : IntegrableOn d (Metric.closedBall 0 R) :=
    hdc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Space) R)
  have hright : IntegrableOn G (Metric.closedBall 0 R) := hGint.integrableOn
  calc
    _ ≤ ∫ x in Metric.closedBall 0 R, Real.exp (1 / 2 : ℝ) * G x := by
      apply setIntegral_mono_on hleft (hright.const_mul _) measurableSet_closedBall
      intro x hx
      have hx' : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      dsimp [G]
      rw [← mul_assoc]
      apply le_mul_of_one_le_left (hd0 x)
      rw [← Real.exp_add]
      apply Real.one_le_exp_iff.mpr
      have hs : ‖x‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg x]
      have hden : 0 < 2 * R ^ 2 := by positivity
      have hf : ‖x‖ ^ 2 / (2 * R ^ 2) ≤ 1 / 2 := by
        apply (div_le_iff₀ hden).mpr
        nlinarith
      convert sub_nonneg.mpr hf using 1 <;> ring
    _ = Real.exp (1 / 2 : ℝ) * ∫ x in Metric.closedBall 0 R, G x := integral_const_mul _ _
    _ ≤ Real.exp (1 / 2 : ℝ) * ∫ x, G x :=
      mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hGint (ae_of_all _ (fun x =>
          mul_nonneg (Real.exp_pos _).le (hd0 x)))) (Real.exp_pos _).le
    _ = _ := by rw [hg R hR]

end ThermalCrystals.Ground.HarmonicTangent
