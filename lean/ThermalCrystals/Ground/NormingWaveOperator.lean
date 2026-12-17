import ThermalCrystals.Ground.FormResolvent
import ThermalCrystals.Ground.WaveSmoother
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic

/-! # Resolvent factors and energy bounds for the wave-smoothed norming test -/

noncomputable section
open scoped ComplexOrder InnerProductSpace CStarAlgebra
namespace ThermalCrystals.Ground

variable {Q K : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The filter and its two inverse-resolvent powers are evaluated at the bounded form resolvent. -/
def normingWavePower (ι : Q →L[ℂ] K) (τ : ℝ) (k : ℕ) : K →L[ℂ] K :=
  cfc (fun ρ : ℝ => waveFilter τ ρ / ρ^k) (formResolvent ι)

/-- One application of the resolvent recovers the preceding filtered operator, even when
zero is in its spectrum. -/
theorem normingWavePower_factor (ι : Q →L[ℂ] K) {τ : ℝ} (hτ : 0 < τ) {k : ℕ} (hk : k+1 ≤ 2) :
    formResolvent ι * normingWavePower ι τ (k+1) = normingWavePower ι τ k := by
  have sa := isSelfAdjoint_formResolvent ι
  unfold normingWavePower
  conv_lhs => lhs; rw [← cfc_id ℝ (formResolvent ι) sa]
  rw [← cfc_mul (id : ℝ → ℝ) _ _ continuous_id.continuousOn
    (continuous_waveFilter_div hτ _ hk).continuousOn]
  apply cfc_congr
  intro x hx
  simp only [id_eq]
  by_cases hz : x = 0
  · subst x
    simp [waveFilter]
  · rw [pow_succ]
    field_simp

theorem norm_normingWavePower_zero (ι : Q →L[ℂ] K) (τ : ℝ) : ‖normingWavePower ι τ 0‖ ≤ 1 := by
  unfold normingWavePower
  apply norm_cfc_le zero_le_one
  intro x hx
  simp only [pow_zero,div_one,Real.norm_eq_abs,waveFilter]
  split
  · exact abs_waveSmoother_le_one _
  · simp

end ThermalCrystals.Ground
