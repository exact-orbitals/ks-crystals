import ThermalCrystals.Ground.SlotHarmonic
import ThermalCrystals.Ground.SlotPairingBound

/-!
# slot harmonicity, unconditional

The scaled pairing bound B8 (`scaled_pairing_bound`, from B3 `form_pair_bound` and B5
`offDiagonal_form`) discharges the only input of `slot_harmonic_of_inputs`, so:

* `slot_harmonic_harm`: for any subsequence `σ` and limit form `Λf` of the tangent pair forms
  along `σ`, the hypothesis `harm` holds: `Λf(Δφ, h) = 0` and `Λf(φ, Δh) = 0` for all tests.
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal InnerProductSpace ContDiff Laplacian

namespace ThermalCrystals.Ground

open PhysicalBoundary PhysicalSpectator SlotHarmonic

/-- **Slot harmonicity composed with the harmonic-tangent package.** For any subsequence `σ` and limit
form `Λf` of the pair forms of the tangent family along `σ`, the hypothesis `harm` holds. -/
theorem slot_harmonic_harm
    {Λ : Lattice} {M : NeutralMotif Λ} (hmom : GroundCountExpMoment M) (hH : GroundUniformH2 M)
    (hT : GroundUniformTagKinetic M) {c : Phys} {a : ℝ} (ha : 0 < a) (hsep : ChartSeparated M c a)
    {G : GroundSequence M} (hG : G.Anchored c (a / 96)) {ℓ : ℝ} {r : ℕ → ℝ} {j : ℕ → ℕ}
    (hd : G.TangentDiagonal c ℓ r j) {σ : ℕ → ℕ} (hσ : StrictMono σ)
    {Λf : (Space → ℂ) → (Space → ℂ) → ℂ}
    (lim : ∀ φ h, IsTest φ → IsTest h →
      Tendsto (fun k => pairForm (G.tangentColumn c r j (σ k)) φ h) atTop (𝓝 (Λf φ h))) :
    ∀ φ h, IsTest φ → IsTest h → Λf (Δ φ) h = 0 ∧ Λf φ (Δ h) = 0 :=
  slot_harmonic_harm_of_inputs scaled_pairing_bound hmom hH hT ha hsep hG hd hσ lim

end ThermalCrystals.Ground
