import ThermalCrystals.Ground.PartialWaveCoefficients
import ThermalCrystals.Ground.PartialWaveLiftDomain

/-! # Shell estimates under the normalized partial-wave lift -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

universe u

namespace ThermalCrystals.Ground

/-- The normalized degree-`k` lift sends the physical mass on a closed annulus to at most
`partialWaveArea k` times that mass in dimension `2k+3`. This includes nonintegrable inputs.
Applying it to each Euler and transverse derivative is the shell-norm step for G1 and G2. -/
def liftedSource_shell_projection_statement : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (k : ℕ) (a : Fin (2 * k + 1)) (f : Phys → H), StronglyMeasurable f →
    ∀ s t : ℝ,
      (∫⁻ X : PartialWaveSpace k in {X | s ≤ ‖X‖ ∧ ‖X‖ ≤ t},
        ‖‖X‖⁻¹ ^ k • angCoeff ⟨k, a⟩ f ‖X‖‖ₑ ^ 2) ≤
        partialWaveArea k * (∫⁻ x : Phys in {x | s ≤ ‖x‖ ∧ ‖x‖ ≤ t}, ‖f x‖ₑ ^ 2)

end ThermalCrystals.Ground
