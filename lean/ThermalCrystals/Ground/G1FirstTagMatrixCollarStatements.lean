import ThermalCrystals.Ground.TwoHoleTailWeights
import ThermalCrystals.Ground.TwoHoleExteriorMultiplier
import ThermalCrystals.Ground.TheoremJBSourceMultiplier

/-! # Geometric and weight inputs for the physical first-tag matrices -/

noncomputable section
open Set Metric

namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary GateKinetic Transport SpectatorSymbol

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n" => M.q * l ^ 3 - 2

/-- One packet collar pays the local geometric inputs for the tested
first-tag matrices in all receiver orders. The fixed sharp j/F factor
is measurable and bounded, using the actual restored field weight. -/
def g1_firstTag_matrix_collar_statement : Prop :=
  ∀ (η : NeutralSmear) {ρ : ℝ}, GreenSmear ρ η.profile →
    ∀ (c R : Phys) (Z ζ o δ : ℝ) (i : ℕ) {t D : ℝ}, 0 < t →
    ‖toCoordCLM Λ‖ * (t + t) < 2 * (δ / 2) →
    (∀ p, crystalNucleus M p = c ∨ D ≤ ‖c - crystalNucleus M p‖) →
    t + t ≤ D →
    let X := cellPoint S c
    let Y := cellPoint S R
    let a := (δ / 2) / (l : ℝ)
    let U := ball (0 : Phys) (t / 4)
    4 * a ≤ dist X Y →
    (∀ x : Phys, ‖x‖ < t → ∀ q : twoHoleExteriorSet n X Y a, ∀ k,
      TorusDistGe S t ((q.val k).1 - (X + greenProjection S x))) ∧
    (∀ x : Phys, ‖x‖ < t → ∀ j b, nucleusCell M l hl j b ≠ X →
      (X + greenProjection S x) - nucleusCell M l hl j b ≠ 0) ∧
    IsOpen (greenOffPole S) ∧
    (∀ y ∈ U, ∀ x ∈ U, R - c + y - x ∈ greenOffPole S) ∧
    BddSymbol ((twoHoleSupport X Y a n).indicator (fun p =>
      twoHoleSmooth X Y (((8 * δ) / (2 : ℝ)^i) / (l : ℝ)) n p /
        E.twoHoleFieldSymbol η c R Z ζ o p))

end ThermalCrystals.Ground.GroundCell
