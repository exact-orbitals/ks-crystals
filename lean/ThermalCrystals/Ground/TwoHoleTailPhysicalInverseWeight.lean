import ThermalCrystals.Ground.TwoHoleTailPhysicalGateFactor
import ThermalCrystals.Ground.TwoHoleTailPhysicalKineticFactor

/-! The inverse of the wider spectator weight carries no hole mask.
It is contractive and recovers the fixed output when applied between
the two adjacent gates. -/

noncomputable section

open MeasureTheory Set

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary Transport GateKinetic SpectatorSymbol ColumnEngine TransverseDomain

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (Γ : GroundCell M l hl)

local notation "S" => Λ.supercell l hl
local notation "nₛ" => (M.q*l^3-2)

private theorem inverse_weight_product {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (p q : ℝ) :
    (u ^ p * v ^ q) * (u ^ (-p) * v ^ (-(q+1/2))) =
      u ^ (0:ℝ) * v ^ (-1/2:ℝ) := by
  calc
    _ = (u ^ p * u ^ (-p)) * (v ^ q * v ^ (-(q+1/2))) := by ring
    _ = _ := by
      rw [← Real.rpow_add hu, ← Real.rpow_add hv, add_neg_cancel,
        show q + -(q+1/2) = -1/2 by ring]

theorem physical_inverse_weight (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (c R : Phys) (Z ζ r_obs p q δ : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hδ : 0 < δ)
    (j : ℕ) :
    let g := Γ.twoHoleGateRep η hη c R Z ζ r_obs p q δ j
    let w := Γ.twoHoleGateRep η hη c R Z ζ r_obs p (q+1/2) δ (j+1)
    let inv := Γ.twoHoleWeightRep η hη c R Z ζ r_obs (-p) (-(q+1/2))
    ‖twoHoleColumnMult S inv‖ ≤ 1 ∧ ∀ f : ColumnSpace' S nₛ,
      twoHoleColumnMult S g (twoHoleColumnMult S inv (twoHoleColumnMult S w f)) =
        twoHoleColumnMult S g f := by
  intro g w inv
  let m := Γ.twoHoleGateRep η hη c R Z ζ r_obs 0 (-1/2) δ j
  have factor (z : SectorConfig nₛ) : g z * inv z = m z := by
    let y : Fin nₛ → Cell := fun k => (z k).1
    have hu := Γ.one_le_twoHoleFieldFn η c R Z ζ r_obs y
    have hv := one_le_twoHoleCountMajorant l (cellPoint S c) (cellPoint S R) y
    change (twoHoleMaskRep (M:=M) (hl:=hl) c R ((8*δ)/(2:ℝ)^j) z *
      Γ.twoHoleWeightFn η c R Z ζ r_obs p q y) *
      Γ.twoHoleWeightFn η c R Z ζ r_obs (-p) (-(q+1/2)) y =
      twoHoleMaskRep (M:=M) (hl:=hl) c R ((8*δ)/(2:ℝ)^j) z *
      Γ.twoHoleWeightFn η c R Z ζ r_obs 0 (-1/2) y
    rw [mul_assoc]
    exact congrArg (twoHoleMaskRep (M:=M) (hl:=hl) c R ((8*δ)/(2:ℝ)^j) z * ·)
      (inverse_weight_product (zero_lt_one.trans_le hu) (zero_lt_one.trans_le hv) p q)
  constructor
  · apply norm_twoHoleColumnMult_le_one
    intro z
    let y : Fin nₛ → Cell := fun k => (z k).1
    have hu := Γ.one_le_twoHoleFieldFn η c R Z ζ r_obs y
    have hv := one_le_twoHoleCountMajorant l (cellPoint S c) (cellPoint S R) y
    have pos : 0 ≤ inv z :=
      (twoHoleWeightRep_le_half Γ η hη c R Z ζ r_obs (-p) (-(q+1/2)) z).1
    rw [abs_of_nonneg pos]
    change Γ.twoHoleWeightFn η c R Z ζ r_obs (-p) (-(q+1/2)) y ≤ 1
    unfold twoHoleWeightFn twoHoleCountFn
    exact (mul_le_mul (Real.rpow_le_one_of_one_le_of_nonpos hu (by linarith))
      (Real.rpow_le_one_of_one_le_of_nonpos hv (by linarith))
      (Real.rpow_nonneg (zero_le_one.trans hv) _) zero_le_one).trans_eq (one_mul _)
  · intro f
    rw [columnMult_apply_of_symbol_factor factor]
    exact columnMult_apply_of_symbol_factor
      (Γ.twoHoleGateRep_factor η hη c R Z ζ r_obs p q δ hδ j) f

end ThermalCrystals.Ground.GroundCell
