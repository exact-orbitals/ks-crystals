import ThermalCrystals.Ground.PartialWaveLift
import ThermalCrystals.Ground.SobolevTraceMixed

/-! # The incoming jet on the padded ball -/

noncomputable section
open MeasureTheory Metric
namespace ThermalCrystals.Ground

/-- A mode agrees with its joint representative on the padded ball.
The kinetic and receiver orders are independent of the chosen weight. -/
def G1RetainedModeJet {d : ℕ} {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (b D : ℝ) (f : PartialWaveSpace d × Phys → K)
    (J : List (Fin (2*d+3)) → List (Fin 3) → PartialWaveSpace d × Phys → K) : Prop :=
  IsMixedSobolevJet (d+1) 2 J ∧ mixedJetNormSq J (d+1) 2 ≤ D^2 ∧
    (∀ᵐ z ∂(volume : Measure (PartialWaveSpace d × Phys)).restrict (ball 0 b), J [] [] z = f z)

end ThermalCrystals.Ground
