import ThermalCrystals.Ground.G1RungTwoFactorStatements
import ThermalCrystals.Ground.G1PhysicalCartesianTaylorStatements
import ThermalCrystals.Ground.G1PhysicalShellLiftStatements

/-! # Exact base of the unit-weight source after the finite paid split -/

noncomputable section
open MeasureTheory Set Metric

namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary Transport GateKinetic SpectatorSymbol

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n" => M.q * l ^ 3 - 2
local notation "K" => ColumnSpace' S n

/-- The raw column after paying the sharp multiplier using the rung-three
field-weighted atoms. Angular projection sees the whole tail and only
the Taylor remainders of the lower modes. -/
def g1RungTwoPaidSplit (hN : 2 ≤ M.q * l ^ 3)
    (g : GreenLocalRepresentative S E.cell.green) (η : NeutralSmear)
    (c R : Phys) (Z ζ o δ : ℝ) (k : ℕ) (z : Phys × Phys) : K :=
  let b (x : Phys) := E.firstTagSymbol hN g c R (δ/2) x z.2
  let F := E.twoHoleFieldSymbol η c R Z ζ o
  let J := E.twoHolePhysicalSmoothMask c R δ
  let W := E.twoHoleWeightMul η c R Z ζ o 1 0
  let j := twoHoleSmooth (cellPoint S c) (cellPoint S R) ((2 * δ) / (l : ℝ)) n
  let T (q : ColumnIndex' n → ℝ) := spectatorMul' S n (fun p => j p * (q p / F p))
  T (b z.1) (J (W (E.twoHoleGaugedAngularTail hN c R ζ k z))) +
    ∑ d ∈ Finset.range k,
      T (g1CartesianRemainder b (k-d) z.1) (J (W (E.g1GaugedBand hN c R ζ d z)))

/-- The unit-weight rung-two source is exactly the signed degree lift of
the finite paid split. The inputs here are sphere integrability and
boundedness of the actual sharp Taylor coefficients, not an ambient
mixed jet or a higher regularity premise. -/
def g1_rungTwo_source_base_statement : Prop :=
  ∀ (hN : 2 ≤ M.q * l ^ 3) (g : GreenLocalRepresentative S E.cell.green)
    (η : NeutralSmear) {ρ : ℝ}, GreenSmear ρ η.profile →
    ∀ (c R : Phys) (Z ζ o δ : ℝ), 0 < δ →
    ∀ (k : ℕ) (a : Fin (2 * k + 1)) (z : PartialWaveSpace k × Phys), 0 < ‖z.1‖ →
    let b := fun x => E.firstTagSymbol hN g c R (δ/2) x z.2
    let f := fun p : Phys × Phys =>
      E.twoHoleBMultiplier hN g c R (δ/2) p.1 p.2 (E.twoHoleGaugedColumn hN c R ζ p)
    let U := E.g1RungTwoPaidSplit hN g η c R Z ζ o δ k
    (∀ᵐ θ : sphere (0 : Phys) 1 ∂sphMeasure, BddSymbol (b (‖z.1‖ • (θ : Phys)))) →
    (∀ j < k, ∀ ι, BddSymbol (g1CartesianCoeff b j ι)) →
    Integrable (fun θ : sphere (0 : Phys) 1 => f (‖z.1‖ • (θ : Phys), z.2)) sphMeasure →
    Integrable (fun θ : sphere (0 : Phys) 1 => Yk ⟨k,a⟩ θ • U (‖z.1‖ • (θ : Phys), z.2)) sphMeasure →
    E.twoHolePhysicalSmoothMask c R (2 * δ) (E.twoHoleLiftedSource hN g c R Z ζ (δ/2) k a z) =
      g1CutoffLift k a (twoHoleKappa Z k) (fun _ => 1) (fun _ => 1) U z

end ThermalCrystals.Ground.GroundCell
