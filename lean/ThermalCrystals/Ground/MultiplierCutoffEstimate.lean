module

public import ThermalCrystals.Ground.MultiplierCutoffPair

/-! # Bounding the integrated signed pairing by the localized quadratic forms -/

@[expose] public noncomputable section
open MeasureTheory Metric Set
open scoped ENNReal ContDiff ComplexConjugate InnerProductSpace
namespace ThermalCrystals.Ground
open Interacting SmoothMultiplier ColumnRegularity
namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "P" => TwoColumnIndex (N-2)
local notation "K" => ColumnSpace' S (N-2)
local notation "X" => Euclid 6
local notation "μ" => (volume : Measure X)
local notation "ν" => twoTagColumnMeasure S (N-2)

private theorem sqrt_pair_bound {x y C : ℝ} (hx : 0 ≤ x) (hC : 0 ≤ C)
    {B : ℝ≥0∞} (bx : ENNReal.ofReal x ≤ B) (byy : ENNReal.ofReal y ≤ B) :
    ENNReal.ofReal (C*Real.sqrt x*Real.sqrt y) ≤ ENNReal.ofReal C*B := by
  let m := max x y
  have hm := hx.trans (le_max_left x y)
  have h : Real.sqrt x*Real.sqrt y ≤ m :=
    (mul_le_mul (Real.sqrt_le_sqrt (le_max_left ..)) (Real.sqrt_le_sqrt (le_max_right ..))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hm)
  rw [mul_assoc,ENNReal.ofReal_mul hC]
  apply mul_le_mul_right
  exact (ENNReal.ofReal_le_ofReal h).trans (by rcases le_total x y with a|a <;> simp [m,max_eq_right a,max_eq_left a,bx,byy])

/-- If the integrated forms of both cutoffs are bounded on the next mask, then
so is the pairing of the signed fields, up to the constant of the mixed form. -/
theorem twoColumn_shifted_pair_of_bound (Γ : GroundCell M l hl) (hn : 2 ≤ N)
    (green : GreenLocalRepresentative S Γ.cell.green) (c R : Phys) (σ : ℝ)
    (cut : FieldTagCutoffs S) {δ a C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (gx : ∀ x ∈ tsupport cut.χ, x-c ∈ ball 0 (greenInjectivityRadius S))
    (gy : ∀ y ∈ tsupport cut.η, y-R ∈ ball 0 (greenInjectivityRadius S))
    (sx : tsupport cut.χ ⊆ closedBall c a) (sy : tsupport cut.η ⊆ closedBall R a)
    (field count : Rep (N-2)) (dm : FirstDerivatives S field) (ds : FirstDerivatives S count)
    (one : ∀ q, 1 ≤ count q)
    (pm : ∀ (π : Equiv.Perm (Fin (N-2))) q, field (q ∘ π) = field q)
    (ps : ∀ (π : Equiv.Perm (Fin (N-2))) q, count (q ∘ π) = count q)
    (t : FieldTest) (B : ℝ≥0∞) :
    let x := greenProjection S c
    let y := greenProjection S R
    let Q (v : K) (w : Phys × Phys) := Γ.twoHoleRegularForm (n:=N-2) (by omega) green x y
       (twoHoleSiteCharge M l hl x) (twoHoleSiteCharge M l hl y) w.1 w.2 v+σ*‖v‖^2
    (∀ u : K, TwoHoleFormDomain x y δ u → ∀ w : Phys × Phys, ‖w‖ ≤ a → ‖u‖^2 ≤ Q u w) →
    (∀ u v : K, TwoHoleFormDomain x y δ u → TwoHoleFormDomain x y δ v →
      ∀ w : Phys × Phys, ‖w‖ ≤ a →
      let entry := fun p : P => (field p.2.2.2:ℂ)*(conj (u p)*v p)
      Integrable entry ν ∧ ‖∫ p, entry p ∂ν‖ ≤ C*(Real.sqrt (Q u w)*Real.sqrt (Q v w))) →
    let q := fun b => Γ.fieldCutoffQuadratic hn green c R σ cut (t.spectatorCutoff b x y δ field count one)
    (∀ b, ENNReal.ofReal (∫ z, q b z ∂μ) ≤ B) →
    t.pair (fun w : X × P => field w.2.2.2.2) (fun w => count w.2.2.2.2)
      (Γ.twoColumnFieldMeasure hn cut x y (2*δ)) ≤ ENNReal.ofReal C*B := by
  intro x y Q mass mixed q cap
  have h := Γ.twoColumn_shifted_pair hn green c R σ cut hδ hC gx gy sx sy field count dm ds one pm ps t mass mixed
  exact h.2.trans (sqrt_pair_bound (integral_nonneg_of_ae (h.1 false)) hC (cap false) (cap true))

end GroundCell
end ThermalCrystals.Ground
