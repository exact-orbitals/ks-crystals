import ThermalCrystals.Ground.SobolevTraceRadial

/-! Small first-variable error on the physical representative of a radial jet. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Metric Set
open scoped Topology

namespace ThermalCrystals.Ground

/-- The threshold can depend on this jet. This is enough to take the
product-ball limit for each individual cell before taking a sequence limit. -/
theorem radialJet_remainder {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [InnerProductSpace ℝ H] [IsScalarTower ℝ ℂ H]
    [CompleteSpace H] {d : ℕ}
    {J : List (Fin (2 * d + 3)) → PartialWaveSpace d → H}
    (hJ : IsHilbertSobolevJet (d + 4) J)
    (rad : ∃ V : ℝ → H, J [] =ᵐ[(volume : Measure (PartialWaveSpace d))] fun X => V ‖X‖)
    {r : ℝ} (hr : 0 < r) {f : PartialWaveSpace d → H} {z : H}
    (base : ∀ᵐ X ∂(volume : Measure (PartialWaveSpace d)), X ∈ ball 0 r → J [] X = f X)
    (hz : hilbertRep (J []) 0 = z) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧
      ∀ᵐ X ∂(volume : Measure (PartialWaveSpace d)).restrict (ball 0 b),
        ‖f X - z‖ ≤ ε * ‖X‖ ^ (3 / 2 : ℝ) := by
  have short : IsHilbertSobolevJet (d + 3) J := by
    simpa only [List.append_nil] using hJ.from_component (i := d + 3) [] (by simp)
  have small := jet_partialWave_littleO_of_radial d H J short rad
  obtain ⟨s, hs, sub⟩ := Metric.mem_nhds_iff.mp (small.bound hε)
  obtain ⟨_, rep⟩ := sobolevEmbed_continuous_ae short (by omega)
  refine ⟨min r s, lt_min hr hs, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae base,
    ae_restrict_of_ae rep] with X hX hbase hrep
  have inr : X ∈ ball 0 r := ball_subset_ball (min_le_left r s) hX
  have ins : X ∈ ball 0 s := ball_subset_ball (min_le_right r s) hX
  have bound : ‖hilbertRep (J []) X - hilbertRep (J []) 0‖ ≤
      ε * ‖‖X‖ ^ (3 / 2 : ℝ)‖ := sub ins
  rw [hrep, hbase inr, hz, Real.norm_of_nonneg
    (Real.rpow_nonneg (norm_nonneg X) _)] at bound
  exact bound

end ThermalCrystals.Ground
