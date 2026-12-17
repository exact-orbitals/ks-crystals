import ThermalCrystals.Ground.TwoHoleTailWeights
import ThermalCrystals.Ground.TheoremJSecondTraceMask
import ThermalCrystals.Ground.TheoremJBSourceMultiplier

/-! # The unit-weight padded factor for a subcritical Taylor remainder -/

noncomputable section
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary Transport GateKinetic SpectatorSymbol

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n" => M.q * l ^ 3 - 2
local notation "K" => ColumnSpace' S n

/-- Unit-weight G1 at rung two pays its multiplier with exactly one field
power of the raw rung-three 2B (`twoHole_conormal_tail_2B_statement`) row. The symbol can be the original sharp
increment or any of the bounded Cartesian remainders of the low bands. -/
def g1_rungTwo_paid_factor_statement : Prop :=
  ∀ (η : NeutralSmear) {ρ : ℝ}, GreenSmear ρ η.profile →
    ∀ (c R : Phys) (Z ζ o δ : ℝ), 0 < δ →
    ∀ (b : ColumnIndex' n → ℝ), BddSymbol b →
    let X := cellPoint S c
    let Y := cellPoint S R
    let F := E.twoHoleFieldSymbol η c R Z ζ o
    let T := spectatorMul' S n (fun p => twoHoleSmooth X Y ((2 * δ) / (l : ℝ)) n p * (b p / F p))
    ∀ v : K,
      E.twoHolePhysicalSmoothMask c R (2 * δ) (spectatorMul' S n b v) =
        T (E.twoHolePhysicalSmoothMask c R δ (E.twoHoleWeightMul η c R Z ζ o 1 0 v))

end ThermalCrystals.Ground.GroundCell
