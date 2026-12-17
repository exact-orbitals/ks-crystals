import ThermalCrystals.Ground.TheoremJBSourceMultiplier
import ThermalCrystals.Ground.TwoHoleTailWeights

/-! # Theorem M: mask and W₁ algebra for the point trace -/

noncomputable section

open MeasureTheory

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary Transport

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

local notation "K" => ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)
local notation "Idx" => ColumnIndex' (M.q * l ^ 3 - 2)

/-- The unit member of W₁ is the identity multiplier. -/
theorem twoHoleWeightW1Mul_one (E : GroundCell M l hl) (η : NeutralSmear) (c R : Phys)
    (Z ζ o : ℝ) : E.twoHoleWeightW1Mul η c R Z ζ o .one = ContinuousLinearMap.id ℂ K := by
  simp only [twoHoleWeightW1Mul, twoHoleWeightMul, TwoHoleWeightW1.exponents,
    Real.rpow_zero, mul_one, spectatorMul'_const, Complex.ofReal_one, one_smul]

private theorem theoremM_weight_bdd (E : GroundCell M l hl) (η : NeutralSmear) {ρ : ℝ}
    (hη : GreenSmear ρ η.profile) (c R : Phys) (Z ζ o p q : ℝ) :
    BddSymbol (fun i : Idx =>
      (E.twoHoleFieldSymbol η c R Z ζ o i) ^ p * (E.twoHoleCountSymbol c R i) ^ q) := by
  let G := E.twoHoleWeightRep η hη c R Z ζ o p q
  change BddSymbol (fun i : Idx => G i.2.2.2)
  exact ⟨G.continuous.measurable.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)),
    ‖G‖, fun i => G.norm_coe_le_norm i.2.2.2⟩

/-- The W₁ operations commute with any fixed smooth spectator mask. -/
theorem twoHoleWeightW1Mul_comm_mask (E : GroundCell M l hl) (η : NeutralSmear) {ρ : ℝ}
    (hη : GreenSmear ρ η.profile) (c R : Phys) (Z ζ o δ : ℝ) (w : TwoHoleWeightW1) (v : K) :
    E.twoHoleWeightW1Mul η c R Z ζ o w (E.twoHolePhysicalSmoothMask c R δ v) =
      E.twoHolePhysicalSmoothMask c R δ (E.twoHoleWeightW1Mul η c R Z ζ o w v) := by
  let S := Λ.supercell l hl
  let n := M.q * l ^ 3 - 2
  let σ := twoHoleSmooth (cellPoint S c) (cellPoint S R) (δ / (l : ℝ)) n
  have hσ : BddSymbol σ := ⟨measurable_twoHoleSmooth _ _ _ _, 1, abs_twoHoleSmooth_le _ _ _ _⟩
  exact spectatorMul'_comm (E.theoremM_weight_bdd η hη c R Z ζ o w.exponents.1 w.exponents.2)
    hσ v

/-- The `S + M` operation in the leading trace-moment bound is the sum of two members of W₁. -/
theorem twoHoleSumWeightMul_eq_W1 (E : GroundCell M l hl) (η : NeutralSmear) {ρ : ℝ}
    (hη : GreenSmear ρ η.profile) (c R : Phys) (Z ζ o : ℝ) :
    E.twoHoleSumWeightMul η c R Z ζ o =
      E.twoHoleWeightW1Mul η c R Z ζ o .countOne + E.twoHoleWeightW1Mul η c R Z ζ o .field := by
  have hS : BddSymbol (E.twoHoleCountSymbol c R) := by
    simpa only [Real.rpow_zero, Real.rpow_one, one_mul] using
      E.theoremM_weight_bdd η hη c R Z ζ o 0 1
  have hM : BddSymbol (E.twoHoleFieldSymbol η c R Z ζ o) := by
    simpa only [Real.rpow_zero, Real.rpow_one, mul_one] using
      E.theoremM_weight_bdd η hη c R Z ζ o 1 0
  simpa only [twoHoleSumWeightMul, twoHoleWeightW1Mul, twoHoleWeightMul,
    TwoHoleWeightW1.exponents, Real.rpow_zero, Real.rpow_one, one_mul, mul_one, Pi.add_def]
    using spectatorMul'_add (S := Λ.supercell l hl) hS hM

end ThermalCrystals.Ground.GroundCell
