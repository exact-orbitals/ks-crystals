import ThermalCrystals.Ground.TwoHoleRadialHarnack

/-! # A neutral smear of every positive radius -/

noncomputable section
open MeasureTheory Metric

namespace ThermalCrystals.Ground

open private exists_positive_radial_smear from ThermalCrystals.Ground.TwoHoleRadialHarnack

/-- Every positive radius carries a neutral smear whose profile is a Green smear of that
radius. -/
theorem exists_neutralSmear_of_pos {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ η : NeutralSmear, GreenSmear ρ η.profile := by
  obtain ⟨κ, h, -⟩ := exists_positive_radial_smear hρ
  exact ⟨NeutralSmear.mk κ h.smooth
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ρ)
      (h.support_ball.trans ball_subset_closedBall))
    h.nonneg h.radial h.mass_one, h⟩

end ThermalCrystals.Ground
