import ThermalCrystals.QuotientBallCutoffEnergy
import ThermalCrystals.QuotientBallShrinking

/-! The radius and level spacing in the energy estimate for the actual quotient. -/
noncomputable section
open MeasureTheory Metric Set
namespace ThermalCrystals.Interior

/-- This constant depends only on ellipticity and the fixed unit cutoff. -/
def shrinkingEnergyConst (ell Λ : ℝ) : ℝ :=
  (Real.pi*4/3)*8/ell*(16*cutoffGradientConst^2*Λ+4*ell)

theorem shrinkingEnergyConst_nonneg {ell Λ : ℝ} (he : 0 < ell) (hΛ : 0 ≤ Λ) :
    0 ≤ shrinkingEnergyConst ell Λ := by unfold shrinkingEnergyConst; positivity

/-- The Caccioppoli energy of every high level has the correct order s²r, with
s=(M−k)/2, provided the normalized source times r² is at most s. -/
theorem energy_for_shrinking {c : Phys} {r ell Λ K M k : ℝ} {U : Phys → ℝ} {D : Fin 3 → Phys → ℝ}
    (hr : 0 < r) (he : 0 < ell) (hΛ : 0 ≤ Λ) (hK : 0 ≤ K) (hk : k < M)
    (h : ∀ i, HasWeakPartialOn U (D i) (ball c (2*r)) i)
    (hE : BallLevelEnergy c (2*r) U D ell Λ K)
    (hM : ∀ᵐ x ∂volume.restrict (ball c (2*r)), U x ≤ M)
    (hsrc : (K/ell)*r^2 ≤ (M-k)/2) :
    (∫ x in ball c r ∩ {x | k<U x}, ‖derivativeField D x‖^2) ≤
      shrinkingEnergyConst ell Λ*((M-k)/2)^2*r := by
  refine (ballLevelEnergy_double hr he hΛ hK hk.le h hE hM).trans ?_
  rw [physical_ball_volume c (by positivity)]
  unfold shrinkingEnergyConst
  have hs : K*r^2 ≤ ell*((M-k)/2) := by
    field_simp [he.ne'] at hsrc
    linarith only [hsrc]
  field_simp [he.ne',hr.ne']
  nlinarith only [hs]

end ThermalCrystals.Interior
