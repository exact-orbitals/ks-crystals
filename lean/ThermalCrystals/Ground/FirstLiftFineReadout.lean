import ThermalCrystals.Ground.G1FirstLiftModeReadout
import ThermalCrystals.Ground.TheoremJMaskNesting
import ThermalCrystals.Ground.TwoHoleTailWeights

/-! # The wider first-lift gate on the fine 2B (`twoHole_conormal_tail_2B_statement`) chart -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary ColumnEngine Transport GateKinetic

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "H₀" => ColumnSpace' S (M.q*l^3-2)

/-- The form cutoff on the fine carrier is invisible to the exact third rung,
on either side of its field and count multiplier. -/
theorem firstLift_j3_finer (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (c R : Phys) (Z ζ o q : ℝ) {δ : ℝ} (hδ : 0 < δ) (v : H₀) :
    let J := E.twoHolePhysicalSmoothMask c R (δ/2)
    let D := twoHoleColumnMult S (E.twoHoleGateRep η hη c R Z ζ (o+ρ) 1 q δ 3)
    D (J v) = D v ∧ J (D v) = D v := by
  intro J D
  let g := E.twoHoleGateRep η hη c R Z ζ (o+ρ) 1 q δ 3
  let f := twoHoleMaskRep (M := M) (hl := hl) c R (δ/2)
  have comm : D (J v) = J (D v) := by
    dsimp only [J]
    rw [E.twoHolePhysicalSmoothMask_eq_columnMult]
    change ((twoHoleColumnMult S g).comp (twoHoleColumnMult S f)) v =
      ((twoHoleColumnMult S f).comp (twoHoleColumnMult S g)) v
    rw [← twoHoleColumnMult_mul, ← twoHoleColumnMult_mul, mul_comm g f]
  suffices right : J (D v) = D v from ⟨comm.trans right, right⟩
  have h3 : E.twoHoleDepthSmoothMask c R δ 3 = E.twoHolePhysicalSmoothMask c R δ := by
    unfold twoHoleDepthSmoothMask
    congr 1 <;> ring
  dsimp only [D]
  rw [← E.twoHoleDepthMask_comp_weight η hη, h3, ContinuousLinearMap.comp_apply]
  let w := E.twoHoleWeightMul η c R Z ζ (o+ρ) 1 q v
  let X := cellPoint S c
  let Y := cellPoint S R
  let n := M.q*l^3-2
  let a := δ/(l:ℝ)
  let b := (δ/2)/(l:ℝ)
  have lp : 0 < (l:ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one hl)
  have ha : 0 < a := div_pos hδ lp
  have hb : 0 < b := div_pos (half_pos hδ) lp
  have nest : 2*b ≤ a := le_of_eq (by dsimp [a,b]; ring)
  change twoHoleSmoothMask S n X Y b (twoHoleSmoothMask S n X Y a w) =
    twoHoleSmoothMask S n X Y a w
  apply Lp.ext
  filter_upwards [twoHoleSmoothMask_coe S n X Y b (twoHoleSmoothMask S n X Y a w),
    twoHoleSmoothMask_coe S n X Y a w] with p h k
  rw [h, k, ← mul_assoc, ← Complex.ofReal_mul,
    mul_comm (twoHoleSmooth X Y b n p), twoHoleSmooth_mul_of_le ha hb nest p]

end ThermalCrystals.Ground.GroundCell
