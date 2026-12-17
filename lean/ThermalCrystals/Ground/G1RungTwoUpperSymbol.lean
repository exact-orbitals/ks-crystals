import ThermalCrystals.Ground.G2TopReceiverBase
import ThermalCrystals.Ground.TheoremJFormTransfer
import ThermalCrystals.Ground.TheoremJBSourcePair

/-! # The depth-two multiplier on the whole G1 tail -/

noncomputable section
open Set
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary Transport GateKinetic SpectatorSymbol

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "ncol" => M.q*l^3-2

/-- The order-zero multiplier in the upper window, including the sharp
cut at δ/2 and the smooth output mask at 2δ. -/
def g1RungTwoUpperSymbol (g : GreenLocalRepresentative S E.cell.green)
    (η : NeutralSmear) (c R : Phys) (Z ζ o δ : ℝ) (v : List (Fin 3)) (i : ℕ)
    (z : Phys × Phys) (p : ColumnIndex' ncol) : ℝ :=
  g1EulerSymbol i (fun x => E.g1ReceiverCartesianSymbol g η c R Z ζ o δ 2 0
    (v.map (fun a => EuclideanSpace.single a (1:ℝ))) z.2 x p) z.1

private theorem upper_sharp_eq {X Y : Cell} {n : ℕ} {a b d : ℝ}
    (hd : 0 < d) (ha : a ≤ d) (hb : b ≤ d) (p : ColumnIndex' n)
    (F : ℝ) (q : ColumnIndex' n → ℝ) :
    twoHoleSmooth X Y d n p / F * (twoHoleSupport X Y a n).indicator q p =
    twoHoleSmooth X Y d n p / F * (twoHoleSupport X Y b n).indicator q p := by
  by_cases hp : p ∈ twoHoleSupport X Y d n
  · rw [indicator_of_mem (twoHoleSupport_anti ha n hp),
        indicator_of_mem (twoHoleSupport_anti hb n hp)]
  · have hz : twoHoleSymbol X Y d n p = 0 := indicator_of_notMem hp _
    rw [twoHoleSmooth_eq_zero hd hz,zero_div,zero_mul,zero_mul]

/-- Rescale only the auxiliary multiplier. Both sharp cuts are one on
the support of the same smooth factor. Equality holds as functions of x
before taking any Euler derivatives, including on the axis. -/
theorem g1_rungTwo_upper_symbol_eq (g : GreenLocalRepresentative S E.cell.green)
    (η : NeutralSmear) (c R : Phys) (Z ζ o : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    E.g1RungTwoUpperSymbol g η c R Z ζ o δ = E.g2ReceiverSymbol g η c R Z ζ o (δ/4) 0 := by
  have hl' : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  have ha : (δ/2)/(l:ℝ) ≤ (2*δ)/(l:ℝ) :=
    div_le_div_of_nonneg_right (by linarith only [hδ]) hl'.le
  have hb : ((δ/4)/2)/(l:ℝ) ≤ (2*δ)/(l:ℝ) :=
    div_le_div_of_nonneg_right (by linarith only [hδ]) hl'.le
  funext v i z p
  let w := v.map (fun a => EuclideanSpace.single a (1:ℝ))
  have he : (fun x => E.g1ReceiverCartesianSymbol g η c R Z ζ o δ 2 0 w z.2 x p) =
      (fun x => E.g1ReceiverCartesianSymbol g η c R Z ζ o (δ/4) 0 0 w z.2 x p) := by
    funext x
    dsimp only [g1ReceiverCartesianSymbol,g1NormalizedReceiverRayRow]
    rw [show 8 * δ / (2:ℝ)^2 = 2*δ by ring,
        show 8 * (δ/4) / (2:ℝ)^0 = 2*δ by ring]
    exact upper_sharp_eq (X := cellPoint S c) (Y := cellPoint S R)
      (by positivity) ha hb p (E.twoHoleFieldSymbol η c R Z ζ o p) _
  exact congrArg (fun f => g1EulerSymbol i f z.1) he

/-- At the empty word the amplitude is exactly the upper summand's
multiplier in g1RungTwoPaidSplit. No smoothness at x = 0 is used. -/
theorem g1_rungTwo_upper_symbol_base (hN : 2 ≤ M.q*l^3)
    (g : GreenLocalRepresentative S E.cell.green) (η : NeutralSmear) (c R : Phys)
    (Z ζ o δ : ℝ) (z : Phys × Phys) :
    let j := twoHoleSmooth (cellPoint S c) (cellPoint S R) ((2*δ)/(l:ℝ)) ncol
    let F := E.twoHoleFieldSymbol η c R Z ζ o
    E.g1RungTwoUpperSymbol g η c R Z ζ o δ [] 0 z =
      fun p => j p * (E.firstTagSymbol hN g c R (δ/2) z.1 z.2 p / F p) := by
  intro j F
  funext p
  let A := twoHoleSupport (cellPoint S c) (cellPoint S R) ((δ/2)/(l:ℝ)) ncol
  have hx : ‖z.1‖ • (‖z.1‖⁻¹ • z.1) = z.1 := by
    by_cases h : z.1 = 0
    · simp [h]
    · rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr h),one_smul]
  change E.g1NormalizedReceiverRayRow g η c R Z ζ o δ 2 0 ‖z.1‖ (‖z.1‖⁻¹ • z.1) [] z.2 p = _
  dsimp only [g1NormalizedReceiverRayRow,firstTagSymbol]
  rw [show 8 * δ / (2:ℝ)^2 = 2*δ by ring]
  by_cases hp : p ∈ A
  · rw [indicator_of_mem hp,indicator_of_mem hp,E.twoHoleFirstTagIncrement_eq_bSource,
      firstTag_pair_eq]
    simp only [g1RayTaylor,Finset.range_zero,Finset.sum_empty,sub_zero,ite_true,
      g1PairReceiverRemainderWord,g1DirectionalWord,smul_neg,hx,← sub_eq_add_neg,pairTaylorFn,j,F]
    ring
  · rw [indicator_of_notMem hp,indicator_of_notMem hp,mul_zero,zero_div,mul_zero]

end ThermalCrystals.Ground.GroundCell
