import ThermalCrystals.Ground.TwoHoleTheoremMAxisForcing
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverGauge
import ThermalCrystals.Ground.TwoHoleLogShellTrace

/-! # The tested source needs no inversion of the spectator mask -/

noncomputable section
open MeasureTheory Set Metric Filter
namespace ThermalCrystals.Ground

/-- Keep the actual tested source as k. The frozen regularity requirement
is on its image, so apply the contraction to the whole ungauged jet. -/
theorem theoremM_forcing_image (d : ℕ) (ζ s : ℝ) (hs : 0 < s) :
    ∃ A : ℝ, 0 ≤ A ∧
    ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [InnerProductSpace ℝ K]
      [IsScalarTower ℝ ℂ K] [CompleteSpace K] (P : K →L[ℝ] K), ‖P‖ ≤ 1 →
    ∀ (G U : List (Fin (2*d+3)) → List (Fin 3) → PartialWaveSpace d × Phys → K),
      IsMixedSobolevJet (d+2) 2 G → IsMixedSobolevJet (d+4) 2 U →
    ∃ J : List (Fin 3) → Phys → K, IsHilbertSobolevJet 2 J ∧
      hilbertJetNormSq J 2 ≤ A * (mixedJetNormSq G (d+2) 2 + mixedJetNormSq U (d+4) 2) ∧
      ∀ᵐ y ∂(volume : Measure Phys), y ∈ ball 0 s →
        J [] y = P (Real.exp (-ζ * ‖y‖) • twoHoleAxisGaugedForcing G U y) := by
  obtain ⟨C, hC, axis⟩ := twoHoleTheoremM_axis_forcing_jet.{0} d
  obtain ⟨D, hD, gauge⟩ := twoHoleTheoremM_receiver_ungauge_jet.{0}
    logShellTrace_yCuspGauge_sobolevEquiv_holds ζ (2*s) (by positivity)
  refine ⟨D*C, mul_nonneg hD hC, ?_⟩
  intro K _ _ _ _ _ P hP G U hg hu
  obtain ⟨L, jet, base, cap⟩ := axis K G U hg hu
  obtain ⟨T, ht, eq, norm⟩ := gauge K L jet
  refine ⟨_, ht.map_clm P, ?_, ?_⟩
  · have hp : ‖P‖^2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) hP 2
    refine (hilbertJetNormSq_map_clm_le ht P).trans ?_
    rw [mul_assoc D C]
    exact (mul_le_of_le_one_left (hilbertJetNormSq_nonneg _ _) hp).trans
      (norm.trans (mul_le_mul_of_nonneg_left cap hD))
  · filter_upwards [base] with y he hy
    have h := eq y (by rwa [show 2*s/2 = s by ring])
    exact congrArg P (h.trans (congrArg (fun v : K => Real.exp (-ζ * ‖y‖) • v) he))

/-- The radial profile is required only almost everywhere. -/
theorem theoremM_even_profile {d : ℕ} {K : Type*}
    {f : PartialWaveSpace d × Phys → K}
    (rad : ∃ p : ℝ × Phys → K, ∀ᵐ z ∂(volume : Measure (PartialWaveSpace d × Phys)),
      f z = p (‖z.1‖,z.2)) :
    ∀ᵐ z ∂(volume : Measure (PartialWaveSpace d × Phys)), f (-z.1,z.2) = f z := by
  obtain ⟨p, hp⟩ := rad
  have mp : MeasurePreserving (fun z : PartialWaveSpace d × Phys => (-z.1,z.2))
      volume volume :=
    ((LinearIsometryEquiv.neg ℝ (E := PartialWaveSpace d)).measurePreserving).prod
      (MeasurePreserving.id (volume : Measure Phys))
  filter_upwards [hp, mp.quasiMeasurePreserving.ae hp] with z h h'
  change f (-z.1,z.2) = p (‖-z.1‖,z.2) at h'
  rw [h', norm_neg, h]

end ThermalCrystals.Ground
