import ThermalCrystals.Ground.OneHoleResidualAssembly
import ThermalCrystals.Ground.ColumnGraph
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # The two gauged sources for the one-hole residual -/

noncomputable section

open MeasureTheory

namespace ThermalCrystals.Ground

open PhysicalBoundary GateKinetic Transport

/-- A radial smooth bump supported in the closed annulus of radii `3/5` and `4/5`. -/
def oneHoleResidualAnnularBump (k : ℕ) (X : PartialWaveSpace k) : ℝ :=
  Real.smoothTransition (‖X‖ ^ 2 - (3 / 5 : ℝ) ^ 2) *
    Real.smoothTransition ((4 / 5 : ℝ) ^ 2 - ‖X‖ ^ 2)

/-- The radial source test at scale `ε`, normalized by the mass of the unit-scale bump. -/
def oneHoleResidualAnnularTest (k : ℕ) (ε : ℝ) (X : PartialWaveSpace k) : ℝ :=
  (ε ^ (2 * k + 3))⁻¹ * (∫ Y, oneHoleResidualAnnularBump k Y)⁻¹ *
    oneHoleResidualAnnularBump k (ε⁻¹ • X)

section Source

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

local notation "S" => Λ.supercell l hl
local notation "n" => spectators M l

/-- The increment of the regular potential, including the increment of the
regular nuclear part, with the Green representative used in the local row. -/
def oneHoleResidualIncrement (E : GroundCell M l hl) (g : GreenLocalRepresentative S E.cell.green)
    (c x : Phys) (q : SectorConfig n) : ℝ :=
  (holeCoulomb M l hl g.value (cellPoint S (c + x)) q -
    holeCoulomb M l hl g.value (cellPoint S c) q) -
    (oneHoleNuclearPart M l hl g (cellPoint S c) x -
      oneHoleNuclearPart M l hl g (cellPoint S c) 0)

/-- The regular increment acting on the exact smooth-masked chart column. -/
def oneHoleResidualIncrementColumn (E : GroundCell M l hl)
    (g : GreenLocalRepresentative S E.cell.green) (c : Phys) (δ : ℝ) (x : Phys) : ColumnSpace S n :=
  let b := oneHoleSmoothMask S n (cellPoint S c) (δ / (l : ℝ))
  curryL2 (columnMeasure S n) (fun x p =>
    (oneHoleResidualIncrement E g c x p.2.2 : ℂ) * b (E.chartColumn c x) p) x

/-- The source `[b,T]F` written using the physical derivatives of the exact smooth mask. -/
def oneHoleResidualCommutatorColumn (E : GroundCell M l hl)
    (c : Phys) (δ : ℝ) (x : Phys) : ColumnSpace S n :=
  let hN := particles_succ M hl
  let D := oneHoleSmoothDerivatives S n (cellPoint S c) (δ / (l : ℝ))
  ∑ i, ∑ j, (columnMult S (D.d i j)
      (E.levelColumn (fun k => hardySectorGradient S (E.cell.ψ k) (Fin.cast hN.symm i.succ) j)
        (cellPoint S (c + x))) +
    (1 / 2 : ℝ) • columnMult S (D.dd i j) (E.chartColumn c x))

/-- Gauge the degree-`k` coefficient of a physical source on the lifted chart. -/
def oneHoleResidualGaugedSource (Z : ℝ) (k : ℕ) (a : Fin (2 * k + 1))
    (f : Phys → ColumnSpace S n) (X : PartialWaveSpace k) : ColumnSpace S n :=
  (Real.exp (oneHoleCuspRate Z k * ‖X‖) * (‖X‖ ^ k)⁻¹) • angCoeff ⟨k, a⟩ f ‖X‖

end Source

/-- The regular-increment source has bounded annular averages at every sufficiently small scale. -/
def oneHole_uniform_residual_increment_statement : Prop :=
  ∀ {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (ρ_c Z δ : ℝ),
    OneHoleCentre M c ρ_c Z → 0 < δ → ∀ k : ℕ,
      ∃ (R C : ℝ) (L₀ : ℕ), 0 < R ∧ R ≤ ρ_c ∧ 0 ≤ C ∧
        ∀ l (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl)
          (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (a : Fin (2 * k + 1)),
          ∀ ε ∈ Set.Ioo 0 R,
            let source := oneHoleResidualGaugedSource Z k a (oneHoleResidualIncrementColumn E g c δ)
            let f := fun X => oneHoleResidualAnnularTest k ε X • source X
            Integrable f volume ∧ ‖∫ X, f X‖ ≤ C

end ThermalCrystals.Ground
