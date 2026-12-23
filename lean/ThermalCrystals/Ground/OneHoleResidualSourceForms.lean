module

public import ThermalCrystals.Ground.OneHoleFormTrace
public import ThermalCrystals.Ground.ColumnGraph
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # The two gauged sources for the one-hole residual -/

@[expose] public noncomputable section

open MeasureTheory

namespace ThermalCrystals.Ground

open Interacting SmoothMultiplier Transport

/-- A radial smooth bump supported in the closed annulus of radii `3/5` and `4/5`. -/
def oneHoleResidualAnnularBump (k : ℕ) (X : MixedSobolev.PartialWaveSpace k) : ℝ :=
  Real.smoothTransition (‖X‖ ^ 2 - (3 / 5 : ℝ) ^ 2) *
    Real.smoothTransition ((4 / 5 : ℝ) ^ 2 - ‖X‖ ^ 2)

/-- The radial source test at scale `ε`, normalized by the mass of the unit-scale bump. -/
def oneHoleResidualAnnularTest (k : ℕ) (ε : ℝ) (X : MixedSobolev.PartialWaveSpace k) : ℝ :=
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
  (holeCoulomb M l hl g.value (reducePosition S (c + x)) q -
    holeCoulomb M l hl g.value (reducePosition S c) q) -
    (oneHoleNuclearPart M l hl g (reducePosition S c) x -
      oneHoleNuclearPart M l hl g (reducePosition S c) 0)

/-- The regular increment acting on the smooth-masked chart column. -/
def oneHoleResidualIncrementColumn (E : GroundCell M l hl)
    (g : GreenLocalRepresentative S E.cell.green) (c : Phys) (δ : ℝ) (x : Phys) : ColumnSpace S n :=
  let b := oneHoleSmoothMask S n (reducePosition S c) (δ / (l : ℝ))
  curryL2 (columnMeasure S n) (fun x p =>
    (oneHoleResidualIncrement E g c x p.2.2 : ℂ) * b (E.chartColumn c x) p) x

/-- The commutator [b,T]F in terms of the physical derivatives of the smooth mask. -/
def oneHoleResidualCommutatorColumn (E : GroundCell M l hl)
    (c : Phys) (δ : ℝ) (x : Phys) : ColumnSpace S n :=
  let hN := particles_succ M hl
  let D := oneHoleSmoothDerivatives S n (reducePosition S c) (δ / (l : ℝ))
  ∑ i, ∑ j, (columnMult S (D.d i j)
      (E.levelColumn (fun k => hardySectorGradient S (E.cell.ψ k) (Fin.cast hN.symm i.succ) j)
        (reducePosition S (c + x))) +
    (1 / 2 : ℝ) • columnMult S (D.dd i j) (E.chartColumn c x))

/-- Gauge the degree-`k` coefficient of a source on the lifted chart. -/
def oneHoleResidualGaugedSource (Z : ℝ) (k : ℕ) (a : Fin (2 * k + 1))
    (f : Phys → ColumnSpace S n) (X : MixedSobolev.PartialWaveSpace k) : ColumnSpace S n :=
  (Real.exp (twoHoleKappa Z k * ‖X‖) * (‖X‖ ^ k)⁻¹) • angCoeff ⟨k, a⟩ f ‖X‖

end Source

end ThermalCrystals.Ground
