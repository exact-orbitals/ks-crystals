import ThermalCrystals.Ground.G1PhysicalT2BandStatements
import ThermalCrystals.Ground.G1ReceiverRayRowStatements

/-! # Normalized G1 receiver product on the exact conditional 2B (`twoHole_conormal_tail_2B_statement`) band -/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff

namespace ThermalCrystals.Ground.GroundCell
open ColumnEngine PhysicalBoundary GateKinetic Transport SpectatorSymbol

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n" => M.q * l ^ 3 - 2
local notation "K" => ColumnSpace' S n

/-- The symbol family indexed by the actual Cartesian receiver word. -/
def g1BandReceiverMul (g : GreenLocalRepresentative S E.cell.green)
    (η : NeutralSmear) (c R : Phys) (Z ζ o δ : ℝ) (i m : ℕ)
    (z : Phys × Phys) (w : List (Fin 3)) : K →L[ℂ] K :=
  spectatorMul' S n (E.g1NormalizedReceiverRayRow g η c R Z ζ o δ i m
    ‖z.1‖ (‖z.1‖⁻¹ • z.1)
    (w.map (fun a => EuclideanSpace.single a (1 : ℝ))) z.2)

/-- Both weak receiver derivatives of the actual product on a fixed first-tag
slice. Positive receiver orders use the selected pair only. -/
def g1BandReceiverProduct (g : GreenLocalRepresentative S E.cell.green)
    (η : NeutralSmear) (c R : Phys) (Z ζ o δ : ℝ) (i m : ℕ)
    (x : Phys) (J : List (Fin 3) → Phys → K) : List (Fin 3) → Phys → K
  | [], y => E.g1BandReceiverMul g η c R Z ζ o δ i m (x,y) [] (J [] y)
  | [a], y => E.g1BandReceiverMul g η c R Z ζ o δ i m (x,y) [] (J [a] y) +
      E.g1BandReceiverMul g η c R Z ζ o δ i m (x,y) [a] (J [] y)
  | [a,b], y =>
      E.g1BandReceiverMul g η c R Z ζ o δ i m (x,y) [] (J [a,b] y) +
        (E.g1BandReceiverMul g η c R Z ζ o δ i m (x,y) [a] (J [b] y) +
         E.g1BandReceiverMul g η c R Z ζ o δ i m (x,y) [b] (J [a] y) +
         E.g1BandReceiverMul g η c R Z ζ o δ i m (x,y) [a,b] (J [] y))
  | _ :: _ :: _ :: _, _ => 0

end ThermalCrystals.Ground.GroundCell
