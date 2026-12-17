import ThermalCrystals.Ground.PartialWaveLift
import ThermalCrystals.Ground.SobolevTraceMixed

/-! # A radial mixed jet on a product chart -/

noncomputable section
open MeasureTheory Metric
namespace ThermalCrystals.Ground

/-- An ordered kinetic rectangle on a common product chart, retaining the radial
profile and the physical identity with its original normalization. -/
def TopZeroChartJet {d : ℕ} {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (p : ℕ) (C r s : ℝ) (f : PartialWaveSpace d × Phys → K)
    (U : List (Fin (2*d+3)) → List (Fin 3) → PartialWaveSpace d × Phys → K) : Prop :=
  IsMixedSobolevJet p 2 U ∧ mixedJetNormSq U p 2 ≤ C^2 ∧
  (∃ profile : ℝ × Phys → K, ∀ᵐ z ∂(volume : Measure (PartialWaveSpace d × Phys)),
    U [] [] z = profile (‖z.1‖, z.2)) ∧
  (∀ᵐ z ∂(volume : Measure (PartialWaveSpace d × Phys)),
    z.1 ∈ ball 0 r → z.2 ∈ ball 0 s → U [] [] z = f z)

end ThermalCrystals.Ground
