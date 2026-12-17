import ThermalCrystals.Ground.ShortTaylorTest
import ThermalCrystals.Ground.NormingFormMultiplier

/-! The detector and its first-tag Taylor tests belong to the same selected form. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
namespace ThermalCrystals.Ground.CFinalGDRetained
open PhysicalBoundary Transport GateKinetic

private theorem first_form_bound {B U a b v : ℝ} (hB : 0 ≤ B)
    (ha : 0 ≤ a) (hab : a ≤ U) (hb : 0 ≤ b) (hbb : b ≤ U)
    (hv : 0 ≤ v) (cap : v^2 ≤ 4*a^2 + B*b^2) :
    B * v ≤ max 1 (B * Real.sqrt (4+B)) * U := by
  have hU := ha.trans hab
  have sq : v^2 ≤ (4+B) * U^2 := by
    rw [add_mul]
    exact cap.trans (add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab 2) (by norm_num))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hbb 2) hB))
  have h := Real.sqrt_le_sqrt sq
  rw [Real.sqrt_sq hv,Real.sqrt_mul (by positivity),Real.sqrt_sq hU] at h
  refine (mul_le_mul_of_nonneg_left h hB).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) hU

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "S(" j ")" => Λ.supercell (T.seq.size j) (T.seq.size_pos j)
local notation "N(" j ")" => (M.q * T.seq.size j ^ 3 - 2)

/-- One form and one bound for the detector and all three first-tag tests. -/
def firstFormAt (green : T.TestGreen) (η : NeutralSmear) (r s β C K U B : ℝ)
    (j : ℕ) (ξ : T.TestColumn j) : Prop :=
    ∃ Q : (T.seq.ensemble j).NormingExteriorForm (Nat.sub_add_cancel (T.two j)).symm
      (green j) (cellPoint S(j) c) (cellPoint S(j) R) (β/(T.seq.size j : ℝ)) C,
    ∀ x : T.TestColumn j, x = ξ ∨ (∃ k : Fin 3, x = T.lowerTest green s j ξ 1 (fun _ => k)) →
      (∃ θ : Q.Carrier, Q.evaluation θ = x ∧ ‖θ‖ ≤ B*U) ∧
      (∀ᵐ p ∂columnMeasure' S(j) N(j), x p ≠ 0 →
        twoHoleSymbol (cellPoint S(j) c) (cellPoint S(j) R) (16*s/(T.seq.size j:ℝ)) N(j) p = 1 ∧
        (T.seq.ensemble j).twoHoleCountSymbol c R p ≤ 3*K ∧
        (T.seq.ensemble j).twoHoleFieldSymbol η c R (centreCharge M c) (M.charge T.p.1) r p ≤ 3*K)

end ThermalCrystals.Ground.CFinalGDRetained
