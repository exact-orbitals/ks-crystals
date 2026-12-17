import ThermalCrystals.Ground.FirstLiftFieldMask
import ThermalCrystals.Ground.FirstLiftRemainder
import ThermalCrystals.Ground.TheoremJMaskNesting

/-! # Receiver slices of the physical signed first-lift source -/

noncomputable section
open MeasureTheory Set Metric
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary Transport LiftRegularity
open private same_real_inner from ThermalCrystals.Ground.PhysicalFrozenToMode
attribute [local instance] InnerProductSpace.complexToReal

private theorem firstLift_slice_signed {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (I : U →L[ℝ] V) (r v : Column 3 U) (g : Column 3 V)
    (a : InnerProductSpace ℝ (Column 3 U)) (b : InnerProductSpace ℝ (Column 3 V))
    (pair : ∀ᵐ y ∂volume, -inner ℝ (r y) (v y) = inner ℝ (g y) (I (v y))) :
    -@inner ℝ (Column 3 U) a.toInner r v =
      @inner ℝ (Column 3 V) b.toInner g (I.compLpL 2 volume v) := by
  let a' : InnerProductSpace ℝ (Column 3 U) := MeasureTheory.L2.innerProductSpace
  let b' : InnerProductSpace ℝ (Column 3 V) := MeasureTheory.L2.innerProductSpace
  rw [same_real_inner a a' r v, same_real_inner b b' g (I.compLpL 2 volume v)]
  change -(∫ y, inner ℝ (r y) (v y)) = ∫ y, inner ℝ (g y) (I.compLpL 2 volume v y)
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards [pair, I.coeFn_compLpL v] with y h e
  rw [e]
  exact h

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "nₛ" => N-2
local notation "H₀" => ColumnSpace' S nₛ
variable (Γ : GroundCell M l hl) {c R : Phys} {δ : ℝ}

/-- Every field-weighted test at rung two is fixed by the form-domain gate. -/
theorem firstLift_field_test_fixed (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (Z ζ o : ℝ) (hδ : 0 < δ) (t : ℝ) (v : H₀) :
    let K := twoHoleColumnMult S (Γ.twoHoleGateRep η hη c R Z ζ (o+ρ) 1 0 δ 2)
    Γ.twoHolePhysicalSmoothMask c R δ (t • K v) = t • K v := by
  intro K
  rw [ContinuousLinearMap.map_smul_of_tower]
  apply congrArg (t • ·)
  dsimp only [K]
  rw [Γ.firstLift_field_gate_eq η hη, ContinuousLinearMap.comp_apply]
  let w := Γ.twoHoleWeightW1Mul η c R Z ζ (o+ρ) .field v
  let X := cellPoint S c
  let Y := cellPoint S R
  let u := Γ.twoHolePhysicalSmoothMask c R (2*δ) w
  have hd : 0 < δ/(l:ℝ) := div_pos hδ (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one hl))
  have ht : 0 < 2*δ/(l:ℝ) := by rw [mul_div_assoc]; positivity
  have le : 2*(δ/(l:ℝ)) ≤ 2*δ/(l:ℝ) := (mul_div_assoc 2 δ (l:ℝ)).symm.le
  apply Lp.ext
  filter_upwards [twoHoleSmoothMask_coe S nₛ X Y (δ/(l:ℝ)) u,
    twoHoleSmoothMask_coe S nₛ X Y (2*δ/(l:ℝ)) w] with p outer innerRow
  change twoHoleSmoothMask S nₛ X Y (δ/(l:ℝ)) u p = u p
  change u p = _ at innerRow
  rw [outer, innerRow, ← mul_assoc, ← Complex.ofReal_mul,
    mul_comm (twoHoleSmooth X Y (δ/(l:ℝ)) nₛ p), twoHoleSmooth_mul_of_le ht hd le p]

/-- The signed Riesz row agrees with the physical G1 source in the receiver
pairing. Only values on the transverse test support enter this identity. -/
theorem firstLift_remainder_slice (hn : 2 ≤ N) {C a b D : ℝ} {K : ℕ → ℝ}
    {gr : GreenLocalRepresentative S Γ.cell.green} {hN : N = nₛ+2}
    {Q : Γ.NormingExteriorForm hN gr (greenProjection S c) (greenProjection S R) (δ/(l:ℝ)) C}
    (F : PhysicalSecondTagFields Q a D K) (G : FullSpectatorFields Q b K)
    (mat : JointPotentialMatrix Q b) (ba : b ≤ a) (hδ : 0 < δ)
    (x : Phys) (hx : ‖x‖ < b) (hx' : ‖greenProjection S x‖ ≤ (δ/2)/(l:ℝ))
    (V : Set Phys) (sub : V ⊆ ball 0 b)
    (u : Phys → Q.Carrier) (w : Phys → H₀) (r v : Column 3 Q.Carrier) (g : Column 3 H₀)
    (base : ∀ᵐ y ∂volume, y ∈ V → Q.evaluation (u y) = Γ.twoHolePhysicalSmoothMask c R δ (w y))
    (row : ∀ᵐ y ∂volume, y ∈ V → r y = G.remainder 0 Fin.elim0 (x,y) (u y))
    (src : ∀ᵐ y ∂volume, y ∈ V → g y = -(Γ.twoHoleBMultiplier hn gr c R (δ/2) x y (w y)))
    (fixed : ∀ᵐ y ∂volume, Γ.twoHolePhysicalSmoothMask c R δ (Q.evaluation (v y)) = Q.evaluation (v y))
    (off : ∀ᵐ y ∂volume, y ∉ V → v y = 0) :
    -inner ℝ r v = inner ℝ g ((Q.evaluation.restrictScalars ℝ).compLpL 2 volume v) := by
  apply firstLift_slice_signed (Q.evaluation.restrictScalars ℝ) r v g
    MeasureTheory.L2.innerProductSpace MeasureTheory.L2.innerProductSpace
  filter_upwards [base, row, src, fixed, off] with y hU hr hg hf ho
  by_cases hy : y ∈ V
  · have hz : ‖(x,y)‖ < b := by
      simpa [Prod.norm_def] using And.intro hx (mem_ball_zero_iff.mp (sub hy))
    rw [hr hy, hg hy, inner_neg_left]
    exact congrArg Neg.neg ((Γ.firstLift_remainder_pair hn F G mat ba hδ (x,y) hz hz.le
      hx' (u y) (v y) (w y) (hU hy) hf).trans
        (same_real_inner MeasureTheory.L2.innerProductSpace InnerProductSpace.complexToReal _ _))
  · rw [ho hy, inner_zero_right, neg_zero]
    exact (inner_zero_right (g y)).symm.trans (congrArg _ (map_zero (Q.evaluation.restrictScalars ℝ)).symm)

end ThermalCrystals.Ground.GroundCell
