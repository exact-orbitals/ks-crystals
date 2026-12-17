import ThermalCrystals.Ground.G1ReceiverRayRowStatements
import ThermalCrystals.Ground.G1EulerSymbolRowStatements

/-! # Transfer readout from the normalized ray rate to a physical Euler shell -/

noncomputable section
open Set
open scoped ContDiff

namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary GateKinetic Transport SpectatorSymbol

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n" => M.q * l ^ 3 - 2

/-- The normalized receiver symbol as a function of the physical first tag. -/
def g1ReceiverCartesianSymbol
    (g : GreenLocalRepresentative S E.cell.green) (η : NeutralSmear)
    (c R : Phys) (Z ζ o δ : ℝ) (i m : ℕ) (w : List Phys) (y : Phys)
    (x : Phys) (p : ColumnIndex' n) : ℝ :=
  E.g1NormalizedReceiverRayRow g η c R Z ζ o δ i m
    ‖x‖ (‖x‖⁻¹ • x) w y p

/-- The literal Cartesian Euler derivative is the log-ray derivative
of the existing normalized receiver symbol at the same tag and word. -/
def g1_receiver_euler_ray_statement : Prop :=
  ∀ (g : GreenLocalRepresentative S E.cell.green) (η : NeutralSmear)
    (c R : Phys) (Z ζ o δ : ℝ) (i m : ℕ) (w : List Phys) (y : Phys)
    (p : ColumnIndex' n) {U : Set Phys}, IsOpen U →
    let b := fun x => E.g1ReceiverCartesianSymbol g η c R Z ζ o δ i m w y x p
    ContDiffOn ℝ ∞ b U → ∀ j x, x ∈ U → x ≠ 0 →
      g1EulerSymbol j b x =
        iteratedDeriv j (fun s => E.g1NormalizedReceiverRayRow g η c R Z ζ o δ i m
          (Real.exp s) (‖x‖⁻¹ • x) w y p) (Real.log ‖x‖)

end ThermalCrystals.Ground.GroundCell
