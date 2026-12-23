module

public import ThermalCrystals.Ground.OneHoleJetTailMeasurability
public import ThermalCrystals.Ground.OneHoleJetTestedShell

/-! Moment and annular test estimates for the residual increment of a one-hole column. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace ThermalCrystals.Ground

open Interacting Transport SmoothMultiplier

/-- Apply the annular test estimate to the squared extended norm on its support. -/
theorem oneHoleResidualAnnularTest_of_lintegral (k : ℕ) {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {ε B : ℝ} (hε : 0 < ε) (hB : 0 ≤ B)
    {u : MixedSobolev.PartialWaveSpace k → H} (hu : StronglyMeasurable u)
    (hmass : (∫⁻ X in oneHoleAnnulus k ε, ‖u X‖ₑ ^ 2) ≤
      ENNReal.ofReal (B ^ 2 * ε ^ (2 * k + 3))) :
    let f := fun X => oneHoleResidualAnnularTest k ε X • u X
    Integrable f volume ∧
      ‖∫ X, f X‖ ≤ Real.sqrt (∫ X, oneHoleResidualAnnularTest k 1 X ^ 2) * (B + 1) := by
  have hsq (X : MixedSobolev.PartialWaveSpace k) : ENNReal.ofReal (‖u X‖ ^ 2) = ‖u X‖ₑ ^ 2 := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hI : IntegrableOn (fun X => ‖u X‖ ^ 2) (oneHoleAnnulus k ε) volume := by
    refine ⟨(hu.norm.measurable.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have he (X : MixedSobolev.PartialWaveSpace k) : ‖(‖u X‖ ^ 2 : ℝ)‖ₑ = ‖u X‖ₑ ^ 2 := by
      rw [Real.eNorm_eq_ofReal (by positivity), hsq]
    simp_rw [he]
    exact hmass.trans_lt ENNReal.ofReal_lt_top
  have hreal : (∫ X in oneHoleAnnulus k ε, ‖u X‖ ^ 2) ≤
      B ^ 2 * ε ^ (2 * k + 3) := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => by positivity)
      (hu.norm.measurable.pow_const 2).aestronglyMeasurable]
    simp_rw [hsq]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hmass
  have hB' : 0 < B + 1 := by positivity
  have hmass' : (∫ X in oneHoleAnnulus k ε, ‖u X‖ ^ 2) ≤
      (B + 1) ^ 2 * ε ^ (2 * k + 3) :=
    hreal.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hB (by linarith) 2) (pow_nonneg hε.le _))
  exact oneHoleResidualAnnularTest_L2_bound k hε hB' hu.aestronglyMeasurable hI hmass'

end ThermalCrystals.Ground
