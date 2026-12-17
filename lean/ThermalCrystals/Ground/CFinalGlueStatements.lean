import ThermalCrystals.Ground.AuxiliaryHoleRemovalStatements
import ThermalCrystals.Ground.OneHoleStatements
import ThermalCrystals.Ground.TheoremJPhysicalStatements
import ThermalCrystals.Ground.TwoHoleLiftStatements
import ThermalCrystals.Ground.FieldWeightedJetStatements

/-!
# The patch-moment inputs of the one-hole coefficient

The transport step `Transport.signed_transport` needs transport budgets for the masked one-hole
trace `oneHoleMaskedTrace E c Z δ k a`. `masked_column_budgets_of_patch_inputs_statement` gives them
from `JetPatchMomentInputs`; `cfinal_oneHole_patch_moment_inputs_statement` states those inputs.
-/

noncomputable section

open MeasureTheory Filter Topology Metric

namespace ThermalCrystals.Ground

open PhysicalBoundary Transport FieldWeightedJets

/-- **Patch-moment inputs for the one-hole coefficient.** For a one-hole centre, a mask scale
`δ > 0` and a degree `k`, there is an admissible smear `(η, r_η)` with the side conditions of
`masked_column_budgets_of_patch_inputs_statement`,
a hole radius `b` and constants, all chosen before the size, such that for all large sizes every
masked trace `oneHoleMaskedTrace E c Z δ k a` satisfies `JetPatchMomentInputs` (operator domain,
hole, mass, global hole residual, restored field on every patch `closedBall v₀ b` at the chart
point of `c`, and count moments of every power at one size threshold). With
`masked_column_budgets_of_patch_inputs_statement` and `jetUnnormalizedBudgets_to_transportBudgets`
this gives the uniform-in-`D` transport budgets of `signed_transport`. -/
def cfinal_oneHole_patch_moment_inputs_statement : Prop :=
  ∀ {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (ρ_c Z δ : ℝ),
    OneHoleCentre M c ρ_c Z → 0 < δ → ∀ (k : ℕ),
      ∃ (η : NeutralSmear) (δ_sm r_η b C_mass C_res C_fld : ℝ) (C_cnt : ℕ → ℝ) (L₀ : ℕ),
        GreenSmear r_η η.profile ∧ 0 < δ_sm ∧
        (∀ n : Fin 3 → ℤ, n ≠ 0 → 8 * δ_sm < ‖fromCoord Λ (fun i => (n i : ℝ))‖) ∧
        2 * r_η ≤ δ_sm ∧ 0 < b ∧ 4 * r_η ≤ b ∧ b ≤ oneHolePhysRadius Λ δ ∧
        0 ≤ C_mass ∧ 0 ≤ C_res ∧ 0 ≤ C_fld ∧ (∀ p, 0 ≤ C_cnt p) ∧
        ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl) (a : Fin (2 * k + 1)),
          JetPatchMomentInputs M η r_η E c b C_mass C_res C_fld C_cnt
            (oneHoleMaskedTrace E c Z δ k a)

end ThermalCrystals.Ground
