module

public import ThermalCrystals.Ground.ScaledColumnEnergy
public import ThermalCrystals.Ground.NormalizedRellichStress

/-!
# The energy of the rescaled column is at most the frequency plus a linear error
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace ThermalCrystals.Ground

open Interacting

/-- Along an anchored ground sequence at a separated centre, the Gaussian Dirichlet energy of the
rescaled column at radius `r` is at most the frequency plus `C r`, eventually in the sequence. -/
theorem GroundSequence.scaledColumn_gaussianEnergy_le_freq_linear
    {Λ : Lattice} {M : NeutralMotif Λ}
    (c : Phys) (a : ℝ) (ha : 0 < a)
    (hsep : ChartSeparated M c a) (G : GroundSequence M) (hanc : G.Anchored c (a / 96)) :
    ∃ C ≥ (0 : ℝ), ∃ r₁ > (0 : ℝ), ∀ᶠ j in atTop, ∀ t, 0 < t → t ≤ r₁ →
      (∑ k, ∫ x : Phys, ‖(G.ensemble j).scaledColumnGradient c t k x‖ ^ 2
        ∂degreeGaussianMeasure) ≤ G.freq c j t + C * t := by
  obtain ⟨C, hC, r₁, hr₁, hstress⟩ :=
    GroundSequence.normalized_rellichStress_le_linear c a ha hsep G hanc
  refine ⟨C, hC, r₁, hr₁, hstress.mono ?_⟩
  intro j hj t ht htr
  obtain ⟨_, _, _, _, henergy⟩ := G.scaledColumn_energy c j ht
  have hs := hj t ht htr
  rw [henergy, sub_eq_add_neg]
  rw [neg_mul] at hs
  exact add_le_add_right hs (G.freq c j t)

end ThermalCrystals.Ground
