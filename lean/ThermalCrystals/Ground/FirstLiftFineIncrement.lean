import ThermalCrystals.Ground.FirstLiftFineGraphMode
import ThermalCrystals.Ground.FirstLiftFieldEnergy

/-! # The exterior radius of the signed source on the fine chart -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal Topology
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary Transport GateKinetic LiftRegularity

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "nₛ" => M.q*l^3-2
local notation "H₀" => ColumnSpace' S nₛ

/-- On J₃ the exterior increment from the fine field equation agrees with
the G1 increment, for the same Green representative. -/
theorem firstLift_j3_increment (hN : 2 ≤ M.q*l^3)
    (gr : GreenLocalRepresentative S E.cell.green) (c R : Phys) {δ : ℝ} (hδ : 0 < δ)
    {x : Phys} (hx : ‖greenProjection S x‖ ≤ ((δ/2)/2)/(l:ℝ)) (y : Phys)
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (Z ζ o : ℝ) (w : H₀) :
    let D := twoHoleColumnMult S (E.twoHoleGateRep η hη c R Z ζ (o+ρ) 1 0 δ 3)
    D (E.twoHoleBMultiplier hN gr c R ((δ/2)/2) x y w) =
      D (E.twoHoleBMultiplier hN gr c R (δ/2) x y w) := by
  intro D
  let X := cellPoint S c
  let Y := cellPoint S R
  let a := ((δ/2)/2)/(l:ℝ)
  let b := (δ/2)/(l:ℝ)
  have lp : 0 < (l:ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one hl)
  have ab : a ≤ b := div_le_div_of_nonneg_right (by linarith) lp.le
  have hb : 0 < b := div_pos (half_pos hδ) lp
  let f := E.firstTagSymbol hN gr c R ((δ/2)/2) x y
  let g := E.firstTagSymbol hN gr c R (δ/2) x y
  have hf := (E.firstTagSymbol_bdd hN gr c R (half_pos (half_pos hδ)) (fun _ => (0,0)) hx y).coe w
  have hg := (E.firstTagSymbol_bdd hN gr c R (half_pos hδ) (fun _ => (0,0)) (hx.trans ab) y).coe w
  have same : E.twoHolePhysicalSmoothMask c R (δ/2) (spectatorMul' S nₛ f w) =
      E.twoHolePhysicalSmoothMask c R (δ/2) (spectatorMul' S nₛ g w) := by
    apply Lp.ext
    filter_upwards [twoHoleSmoothMask_coe S nₛ X Y b (spectatorMul' S nₛ f w),
      twoHoleSmoothMask_coe S nₛ X Y b (spectatorMul' S nₛ g w),hf,hg] with p u v m k
    change twoHoleSmoothMask S nₛ X Y b (spectatorMul' S nₛ f w) p =
      twoHoleSmoothMask S nₛ X Y b (spectatorMul' S nₛ g w) p
    change spectatorMul' S nₛ f w p = (f p : ℂ) * w p at m
    change spectatorMul' S nₛ g w p = (g p : ℂ) * w p at k
    rw [u,v,m,k]
    by_cases hp : p ∈ twoHoleSupport X Y b nₛ
    · have ha : p ∈ twoHoleSupport X Y a nₛ := fun i =>
        ⟨(mul_le_mul_of_nonneg_left ab (by norm_num : (0:ℝ) ≤ 2)).trans (hp i).1,
         (mul_le_mul_of_nonneg_left ab (by norm_num : (0:ℝ) ≤ 2)).trans (hp i).2⟩
      have e : f p = g p := by
        change (twoHoleSupport X Y a nₛ).indicator
          (fun j => E.twoHoleFirstTagIncrement hN gr c R x y j.2.2.2) p =
          (twoHoleSupport X Y b nₛ).indicator
          (fun j => E.twoHoleFirstTagIncrement hN gr c R x y j.2.2.2) p
        rw [indicator_of_mem ha, indicator_of_mem hp]
      rw [e]
    · have hz : twoHoleSymbol X Y b nₛ p = 0 := by simp [twoHoleSymbol,hp]
      rw [twoHoleSmooth_eq_zero hb hz, Complex.ofReal_zero, zero_mul, zero_mul]
  rw [E.twoHoleBMultiplier_eq, E.twoHoleBMultiplier_eq]
  exact ((E.firstLift_j3_finer η hη c R Z ζ o 0 hδ _).1.symm.trans
    (congrArg D same)).trans (E.firstLift_j3_finer η hη c R Z ζ o 0 hδ _).1

end ThermalCrystals.Ground.GroundCell
