import ThermalCrystals.Ground.OneHoleJetTailMeasurability
import ThermalCrystals.Ground.OneHoleJetTestedShell

/-! # Moment and test estimates for the one-hole increment assembly -/

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace ThermalCrystals.Ground

open PhysicalBoundary Transport GateKinetic

/-- Widening the smooth hole preserves the moments with the same observation data. -/
theorem OneHoleChartMoments.of_narrower {Λ : Lattice} {M : NeutralMotif Λ}
    {c : Phys} {δs δ r_obs : ℝ} {η : NeutralSmear} {A A' : ℕ}
    (hδs : 0 < δs) (hδ : 2 * δs ≤ δ) (hA : A' ≤ A)
    (mom : oneHoleChartMoments M c δs r_obs η A) :
    oneHoleChartMoments M c δ r_obs η A' := by
  intro a b ha R
  obtain ⟨C, L₀, hC, hmass⟩ := mom a b (ha.trans hA) R
  refine ⟨C, L₀, hC, ?_⟩
  intro l hl hL E
  let S := Λ.supercell l hl
  let n := spectators M l
  let y := cellPoint S c
  have hlpos : 0 < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
  have hδsred : 0 < δs / (l : ℝ) := div_pos hδs hlpos
  have hδred : 2 * (δs / (l : ℝ)) ≤ δ / (l : ℝ) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hδ hlpos.le
  refine (lintegral_mono fun x => ?_).trans (hmass l hl hL E)
  refine lintegral_mono_ae ?_
  let v := E.chartColumn c x
  filter_upwards [oneHoleSmoothMask_coe S n y (δ / (l : ℝ)) v,
    oneHoleSmoothMask_coe S n y (δs / (l : ℝ)) v] with p hwide hnarrow
  have hmul : oneHoleSmoothSymbol y (δs / (l : ℝ)) n p *
      oneHoleSmoothSymbol y (δ / (l : ℝ)) n p =
      oneHoleSmoothSymbol y (δ / (l : ℝ)) n p :=
    oneHoleSmoothRep_mul_of_scale y hδsred hδred n p.2.2
  have hv : oneHoleSmoothMask S n y (δ / (l : ℝ)) v p =
      (oneHoleSmoothSymbol y (δ / (l : ℝ)) n p : ℂ) *
        oneHoleSmoothMask S n y (δs / (l : ℝ)) v p := by
    rw [hwide, hnarrow, ← mul_assoc, mul_comm
      (oneHoleSmoothSymbol y (δ / (l : ℝ)) n p : ℂ)
      (oneHoleSmoothSymbol y (δs / (l : ℝ)) n p : ℂ), ← Complex.ofReal_mul, hmul]
  have hnorm : ‖oneHoleSmoothMask S n y (δ / (l : ℝ)) v p‖ ≤
      ‖oneHoleSmoothMask S n y (δs / (l : ℝ)) v p‖ := by
    rw [hv, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (abs_oneHoleSmoothSymbol_le y (δ / (l : ℝ)) n p)
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)) _

/-- Apply the annular test estimate to the squared extended norm on its support. -/
theorem oneHoleResidualAnnularTest_of_lintegral (k : ℕ) {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {ε B : ℝ} (hε : 0 < ε) (hB : 0 ≤ B)
    {u : PartialWaveSpace k → H} (hu : StronglyMeasurable u)
    (hmass : (∫⁻ X in oneHoleAnnulus k ε, ‖u X‖ₑ ^ 2) ≤
      ENNReal.ofReal (B ^ 2 * ε ^ (2 * k + 3))) :
    let f := fun X => oneHoleResidualAnnularTest k ε X • u X
    Integrable f volume ∧
      ‖∫ X, f X‖ ≤ Real.sqrt (∫ X, oneHoleResidualAnnularTest k 1 X ^ 2) * (B + 1) := by
  have hsq (X : PartialWaveSpace k) : ENNReal.ofReal (‖u X‖ ^ 2) = ‖u X‖ₑ ^ 2 := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hI : IntegrableOn (fun X => ‖u X‖ ^ 2) (oneHoleAnnulus k ε) volume := by
    refine ⟨(hu.norm.measurable.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have he (X : PartialWaveSpace k) : ‖(‖u X‖ ^ 2 : ℝ)‖ₑ = ‖u X‖ₑ ^ 2 := by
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
