import ThermalCrystals.Ground.TwoHoleTailWeights
import ThermalCrystals.Ground.TwoHoleTheoremMWeights
import ThermalCrystals.Ground.TheoremJSecondTraceMask

/-! # Weighted observations on a two-hole column

Keep the physical depth and weight in the statement. The equality for a
single column also works under an almost-everywhere equality of chart rows.
-/

noncomputable section

namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary Transport GateKinetic

namespace GateTransport

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "K" => ColumnSpace' S (M.q*l^3-2)

/-- Apply the physical depth mask and the chosen weight as a single gate. -/
theorem observe (μ : NeutralSmear) {ρ : ℝ} (hμ : GreenSmear ρ μ.profile)
    (c R : Phys) (Z ζ o δ : ℝ) (t : TwoHoleWeightW1) (i : ℕ) (v : K) :
    E.twoHoleDepthSmoothMask c R δ i (E.twoHoleWeightW1Mul μ c R Z ζ o t v) =
      twoHoleColumnMult S (E.twoHoleGateRep μ hμ c R Z ζ o t.exponents.1 t.exponents.2 δ i) v :=
  DFunLike.congr_fun (E.twoHoleDepthMask_comp_weight μ hμ c R Z ζ o
    t.exponents.1 t.exponents.2 δ i) v

/-- At depth two the physical radius is 2δ, so the gate absorbs a preceding
δ mask. The hypothesis is on the physical radius before scaling. -/
theorem absorb (μ : NeutralSmear) {ρ : ℝ} (hμ : GreenSmear ρ μ.profile)
    (c R : Phys) (Z ζ o : ℝ) {δ : ℝ} (hδ : 0 < δ) (t : TwoHoleWeightW1) :
    let P := twoHoleColumnMult S (E.twoHoleGateRep μ hμ c R Z ζ o t.exponents.1 t.exponents.2 δ 2)
    ∀ v : K, P (E.twoHolePhysicalSmoothMask c R δ v) = P v := by
  intro P v
  have read := observe E μ hμ c R Z ζ o δ t 2
  refine (read (E.twoHolePhysicalSmoothMask c R δ v)).symm.trans (Eq.trans ?_ (read v))
  rw [E.twoHoleWeightW1Mul_comm_mask μ hμ c R Z ζ o δ t, twoHoleDepthSmoothMask,
    show 8*δ/(2:ℝ)^2 = 2*δ by ring]
  exact E.twoHolePhysicalSmoothMask_comp_of_two_le c R hδ le_rfl _

end GateTransport
end ThermalCrystals.Ground.GroundCell
