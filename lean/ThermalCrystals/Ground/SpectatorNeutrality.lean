module

public import ThermalCrystals.Ground.LocalNeutrality

/-! # Local neutrality of the spectators -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal ContDiff

namespace ThermalCrystals.Ground.Transport
open Interacting LocalEnergy

/-- The expected weighted number of spectators in a ball of radius `D` agrees with the uniform
background up to `C * D ^ 2`. The Gauss theorem bounds the difference by the field energy near the
boundary, and replacing point charges by smeared ones costs a count. -/
theorem spectator_neutrality (η : NeutralSmear) {a : ℝ}
    (hη : GreenSmear a η.profile) {ψ : Phys → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hsupp : ∀ u, 2 < ‖u‖ → ψ u = 0) {F N : ℝ} (hF0 : 0 ≤ F) (hN0 : 0 ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Lattice) {G : Cell → ℝ}, IsPeriodicGreen S G →
      ∀ {n : ℕ} (μ : Measure (Fin n → Cell × Fin 2)) [IsProbabilityMeasure μ]
        (c : Phys) (D r : ℝ), 0 < D → ChartFits S r → 2 * D + a ≤ 2 * r →
      (∫⁻ x, ENNReal.ofReal (CubePartition.fieldEnergy (closedBall 0 (2 * D))
        (smearChart S G η (electronCharges x) (toCoord S c))) ∂μ ≤ ENNReal.ofReal (F * D ^ 3)) →
      (∫⁻ x, ENNReal.ofReal (electronCount (torusBall S c (2 * D + a)) x) ∂μ ≤
        ENNReal.ofReal (N * D ^ 3)) →
      |(∫ x, ∑ i, ψ (D⁻¹ • (chartPoint S c (x i).1 - c)) ∂μ) -
        (n : ℝ) / S.vol * (D ^ 3 * ∫ u, ψ u)| ≤ C * D ^ 2 := by
  obtain ⟨K, hK⟩ := exists_lipschitz_of_compact hψ (cutoffSupport_compact hsupp)
  have hK0 := cutoffLipschitz_nonneg hK
  have ha := hη.radius_pos
  let V : ℝ := volume.real (ball (0 : Phys) 1)
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨K * ((4 * Real.pi)⁻¹ * Real.sqrt (8 * V * F) + a * N), by positivity, ?_⟩
  intro S G hG n μ _ c D r hD hfit hmargin hF hN
  have h := cutoff_expectation S hG η hη hfit hmargin c (comp_smul_contDiff hψ D)
    (comp_smul_eq_zero hsupp hD) (comp_smul_lipschitz hK hD) [] μ
    (F := F * D ^ 3) (N := N * D ^ 3) (by positivity) (by positivity) hF hN
  have hroot : Real.sqrt ((2 * D) ^ 3 * V * (F * D ^ 3)) =
      Real.sqrt (8 * V * F) * D ^ 3 := by
    rw [show (2 * D) ^ 3 * V * (F * D ^ 3) = (8 * V * F) * (D ^ 3) ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [integral_comp_inv_smul ψ hD, volume_closedBall_eq (by positivity : (0 : ℝ) ≤ 2 * D)] at h
  simp only [cutoffCharge, chargeCount, List.map_nil, List.sum_nil, probReal_univ, one_mul,
    mul_one, zero_sub, neg_div, neg_mul, neg_neg, zero_add] at h
  refine h.trans_eq ?_
  rw [hroot]
  field_simp

end ThermalCrystals.Ground.Transport
