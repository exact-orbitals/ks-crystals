import ThermalCrystals.Ground.TheoremJSecondTraceMask
import ThermalCrystals.Ground.TwoHoleTheoremMWeights

/-! # Absorb the seed mask in a tighter physical observation -/

noncomputable section
set_option autoImplicit false

namespace ThermalCrystals.Ground.ColdGain
open PhysicalBoundary Transport GroundCell

/-- A second δ mask can be absorbed after the final 2δ mask.
This holds at the given observation radius for every W₁ weight. -/
theorem physicalWeightAbsorb {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (μ : NeutralSmear) {ρ : ℝ} (hμ : GreenSmear ρ μ.profile)
    (c R : Phys) (Z ζ o : ℝ) {δ : ℝ} (hδ : 0 < δ) (wt : TwoHoleWeightW1) :
    let J := (E.twoHolePhysicalSmoothMask c R δ).restrictScalars ℝ
    let T := (E.twoHolePhysicalSmoothMask c R (2*δ)).restrictScalars ℝ
    let A := ((E.twoHolePhysicalSmoothMask c R δ).comp
      (E.twoHoleWeightW1Mul μ c R Z ζ o wt)).restrictScalars ℝ
    (T.comp A).comp J = T.comp A := by
  intro J T A
  let W := (E.twoHoleWeightW1Mul μ c R Z ζ o wt).restrictScalars ℝ
  have collapse (v) : T (J v) = T v :=
    E.twoHolePhysicalSmoothMask_comp_of_two_le c R hδ le_rfl v
  apply ContinuousLinearMap.ext
  intro v
  have move : W (J v) = J (W v) :=
    E.twoHoleWeightW1Mul_comm_mask μ hμ c R Z ζ o δ wt v
  change T (J (W (J v))) = T (J (W v))
  rw [move, collapse]

end ThermalCrystals.Ground.ColdGain
