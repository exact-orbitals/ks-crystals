import ThermalCrystals.Ground.TheoremJBSourcePair
import ThermalCrystals.Ground.TwoHoleTailWeights
import ThermalCrystals.Ground.TheoremJSecondTraceMask
import ThermalCrystals.Ground.G1EulerRemainderStatements
import ThermalCrystals.Ground.TheoremJBSourceIncrement

/-! # Explicit normalized receiver symbols for the physical ray remainder -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff Topology Nat

namespace ThermalCrystals.Ground

/-- An ordered real directional derivative word. -/
def g1DirectionalWord : List Phys → (Phys → ℝ) → Phys → ℝ
  | [], F => F
  | a :: w, F => fun x => fderiv ℝ (g1DirectionalWord w F) x a

/-- After taking the receiver word, the pair remainder is the difference
at the two displaced arguments, minus the positive-order ray Taylor terms.
The constant Taylor coefficient is zero. -/
def g1PairReceiverRemainderWord (F : Phys → ℝ) (m : ℕ) (r : ℝ) (u : Phys)
    (w : List Phys) (b : Phys) : ℝ :=
  g1DirectionalWord w F (b + r • u) - g1DirectionalWord w F b -
    ∑ j ∈ Finset.range m, if j = 0 then 0 else
      (r ^ j / j.factorial) * g1DirectionalWord (List.replicate j u ++ w) F b

end ThermalCrystals.Ground

namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary GateKinetic Transport SpectatorSymbol

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n" => M.q * l ^ 3 - 2

/-- Literal normalized G1 ray remainder and all of its receiver rows.
The regular term is independent of the receiver and occurs only at the
empty word. The multiplication mask and field denominator are fixed. -/
def g1NormalizedReceiverRayRow (g : GreenLocalRepresentative S E.cell.green)
    (η : NeutralSmear) (c R : Phys) (Z ζ o δ : ℝ) (i m : ℕ)
    (r : ℝ) (u : Phys) (w : List Phys) (y : Phys) (p : ColumnIndex' n) : ℝ :=
  let A := twoHoleSupport (cellPoint S c) (cellPoint S R) ((δ/2)/(l:ℝ)) n
  let j := twoHoleSmooth (cellPoint S c) (cellPoint S R) (((8 * δ) / (2 : ℝ)^i) / (l : ℝ)) n
  let F := E.twoHoleFieldSymbol η c R Z ζ o
  let h (s : ℝ) := twoHoleOneTagIncrement M l hl g (cellPoint S c) (s • u) p.2.2.2
  j p / F p * A.indicator (fun _ =>
    (if w = [] then h r - g1RayTaylor m h r else 0) +
      g1PairReceiverRemainderWord ((Λ.supercell l hl).lift g.value) m r (-u) w (R - c + y)) p

/-- The empty receiver word is the literal normalized sharp first-tag ray
remainder, with the actual field denominator and exterior mask. -/
def g1_normalizedReceiverRayRow_zero_statement : Prop :=
  ∀ (hN : 2 ≤ M.q * l ^ 3) (g : GreenLocalRepresentative S E.cell.green)
    (η : NeutralSmear) (c R : Phys) (Z ζ o δ : ℝ) (i m : ℕ)
    (r : ℝ) (u y : Phys) (p : ColumnIndex' n)
    {V : Set Phys} (_hV : IsOpen V) (_hL : ContDiffOn ℝ ∞ ((Λ.supercell l hl).lift g.value) V)
    (_hy : R - c + y ∈ V)
    (_hReg : ContDiffAt ℝ ∞ (fun (s : ℝ) =>
      twoHoleOneTagIncrement M l hl g (cellPoint S c) (s • u) p.2.2.2) 0),
    let j := twoHoleSmooth (cellPoint S c) (cellPoint S R) (((8 * δ) / (2 : ℝ)^i) / (l : ℝ)) n
    let F := E.twoHoleFieldSymbol η c R Z ζ o
    let b (s : ℝ) := E.firstTagSymbol hN g c R (δ/2) (s • u) y p
    E.g1NormalizedReceiverRayRow g η c R Z ζ o δ i m r u [] y p =
      (j p / F p) * (b r - g1RayTaylor m b r)

end ThermalCrystals.Ground.GroundCell
