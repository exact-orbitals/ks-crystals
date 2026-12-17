import ThermalCrystals.Ground.G1ReceiverEulerShellStatements
import ThermalCrystals.Ground.TwoHoleExteriorMultiplier

/-! # The actual lower bands on the joint two-tag collar -/

noncomputable section
open Set Metric
open scoped ContDiff

namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary Transport GateKinetic SpectatorSymbol

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n" => M.q * l ^ 3 - 2

/-- The physical, normalized Taylor remainder of every band is the evaluation
of one joint smooth compact model on the sharp support. The exterior cutoff
and restored field factor are fixed in both tags. No differentiated multiplier
or operator regularity is a hypothesis. -/
def g1_rungTwo_joint_taylor_model_statement : Prop :=
  ∀ (g : GreenLocalRepresentative S E.cell.green) (η : NeutralSmear)
    (c R : Phys) (Z ζ o δ : ℝ) (m : ℕ) (w : List Phys) {t : ℝ},
    0 < t → t ≤ greenInjectivityRadius S →
    let c₀ := cellPoint S c
    let c₁ := cellPoint S R
    let a₀ := (δ/2)/(l:ℝ)
    let D := twoHoleExteriorSet n c₀ c₁ a₀
    let X := ball (0 : Phys) (t/4)
    (∀ x : Phys, ‖x‖ < t → ∀ q : D, ∀ k,
      TorusDistGe S t ((q.val k).1 - (c₀ + greenProjection S x))) →
    (∀ x : Phys, ‖x‖ < t → ∀ j b, nucleusCell M l hl j b ≠ c₀ →
      (c₀ + greenProjection S x) - nucleusCell M l hl j b ≠ 0) →
    ∀ {Y V : Set Phys}, IsOpen V → ContDiffOn ℝ ∞ ((S).lift g.value) V →
    (∀ y ∈ Y, R-c+y ∈ V) → (∀ x ∈ X, ∀ y ∈ Y, R-c+y-x ∈ V) →
    let A := twoHoleSupport c₀ c₁ a₀ n
    let a (p : ColumnIndex' n) := twoHoleSmooth c₀ c₁ (((8*δ)/(2:ℝ)^2)/(l:ℝ)) n p /
      E.twoHoleFieldSymbol η c R Z ζ o p
    let b (z : Phys × Phys) := E.g1ReceiverCartesianSymbol g η c R Z ζ o δ 2 m w z.2 z.1
    ∃ F : Phys × Phys → C(D,ℝ), ContDiffOn ℝ ∞ F (X ×ˢ Y) ∧
      (∀ z ∈ X ×ˢ Y, ∀ p, ∀ hp : p ∈ A, b z p = a p * F z ⟨p.2.2.2,hp⟩) ∧
      ∀ z p, p ∉ A → b z p = 0

end ThermalCrystals.Ground.GroundCell
