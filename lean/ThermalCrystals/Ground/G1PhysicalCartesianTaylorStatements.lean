import ThermalCrystals.Ground.G1PhysicalSubcriticalStatements
import ThermalCrystals.Ground.G1EulerRemainderStatements
import ThermalCrystals.Ground.TheoremJBSourceTaylor
import ThermalCrystals.Ground.TheoremJBSourceIncrement
import ThermalCrystals.Ground.TheoremJBSourcePair
import ThermalCrystals.Ground.G1PhysicalCollarStatements

/-! # Cartesian Taylor cancellation for the exact weighted G1 source -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff Topology Nat

namespace ThermalCrystals.Ground
/-- Exact Cartesian coefficient of a spectator symbol. The factorial is
absorbed in the fixed spectator operator, not the homogeneous polynomial. -/
def g1CartesianCoeff {n : ℕ} (b : Phys → ColumnIndex' n → ℝ) (j : ℕ)
    (ι : Fin j → Fin 3) (p : ColumnIndex' n) : ℝ :=
  iteratedFDeriv ℝ j (fun x => b x p) 0 (unitVecs ι) / j.factorial

/-- Subtract the Taylor orders below the required drop k-d. -/
def g1CartesianRemainder {n : ℕ} (b : Phys → ColumnIndex' n → ℝ) (m : ℕ)
    (x : Phys) (p : ColumnIndex' n) : ℝ :=
  b x p - ∑ j ∈ Finset.range m, ∑ ι : Fin j → Fin 3,
    peval (monoPoly ι) x * g1CartesianCoeff b j ι p

/-- Restricting the Cartesian remainder to a ray gives the scalar radial
remainder used in the field-weighted log-radius estimate. -/
def g1_cartesianRemainder_ray_statement : Prop :=
  ∀ {n : ℕ} (b : Phys → ColumnIndex' n → ℝ)
    {U : Set Phys} (_hU : IsOpen U) (_h0 : (0 : Phys) ∈ U)
    (p : ColumnIndex' n) (_hb : ContDiffOn ℝ ∞ (fun x => b x p) U)
    (m : ℕ) (r : ℝ) (u : Phys),
    g1CartesianRemainder b m (r • u) p =
      b (r • u) p - g1RayTaylor m (fun s : ℝ => b (s • u) p) r

end ThermalCrystals.Ground

namespace ThermalCrystals.Ground.GroundCell
open ColumnEngine PhysicalBoundary GateKinetic Transport SpectatorSymbol

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n" => M.q * l ^ 3 - 2
local notation "K" => ColumnSpace' S n

end ThermalCrystals.Ground.GroundCell
