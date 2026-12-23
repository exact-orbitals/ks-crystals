module

public import ThermalCrystals.Ground.NuclearFormBound
public import ThermalCrystals.Ground.FrequencyCountBound
public import ThermalCrystals.Ground.TagKineticUniform
public import ThermalCrystals.Ground.ColumnGaussRellich
public import ThermalCrystals.Ground.ColumnChartGradient
public import ThermalCrystals.Ground.GaussianFrequencyDerivative
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# The tagged column in chart coordinates

* The class `IsTest` of smooth compactly supported test functions on `ℝ³`.
* The tagged column in chart coordinates, its rescaling normalized by the finite-volume Gaussian
  mass, the column `(K_spec + V_z - E₀) F(z)`, and the shifted form `W^K_y[v]` on any vector.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal InnerProductSpace ContDiff Laplacian

namespace ThermalCrystals.Ground.ColumnChart

/-- `IsTest`: smooth (`∞`) and compactly supported. -/
def IsTest (φ : Phys → ℂ) : Prop := ContDiff ℝ ∞ φ ∧ HasCompactSupport φ

end ThermalCrystals.Ground.ColumnChart

namespace ThermalCrystals.Ground

open Interacting Spectator ColumnChart

variable {Λ : Lattice}

section Cell

variable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- The tagged column about the physical centre `c` in chart coordinates:
`F(x) = F_E(c + x)` on the periodic lift of the supercell. -/
def GroundCell.chartColumn (E : GroundCell M l hl) (c : Phys) (x : Phys) :
    ColumnSpace (Λ.supercell l hl) (spectators M l) :=
  (Λ.supercell l hl).lift E.column (c + x)

/-- The chart column is strongly measurable. -/
theorem GroundCell.chartColumn_stronglyMeasurable (E : GroundCell M l hl) (c : Phys) :
    StronglyMeasurable (E.chartColumn c) :=
  E.column_stronglyMeasurable.comp_measurable
    ((measurable_greenProjection _).comp (measurable_const_add c))

/-- The scaled column `F*(ξ) = (r³/M_E(r))^{1/2} F(r ξ)`, normalized by the finite-volume
Gaussian mass `M_E(r)`. -/
def GroundCell.scaledColumn (E : GroundCell M l hl) (c : Phys) (r : ℝ) (ξ : Phys) :
    ColumnSpace (Λ.supercell l hl) (spectators M l) :=
  ((Real.sqrt (r ^ 3 / (E.gaussMass c r).toReal) : ℝ) : ℂ) • E.chartColumn c (r • ξ)

/-- The column `(K_spec + V_z - E₀) F(z)`. By `column_graph` it is `-(-½Δ_z F)(z)` a.e., so the
tagged equation reads `Δ F = 2 · stressColumn`. -/
def GroundCell.stressColumn (E : GroundCell M l hl) (z : Cell) :
    ColumnSpace (Λ.supercell l hl) (spectators M l) :=
  E.restKinColumn z + E.potentialColumn z - (E.groundEnergy : ℂ) • E.column z

/-- The shifted form `W^K_y[v] = 𝔳_y[v] + (Z/|y - c|)‖v‖² + K ⟨v, (1 + N_U)² v⟩` with the tag at
`y`, on an arbitrary column vector `v`. -/
def GroundCell.shiftedForm (E : GroundCell M l hl) (c : Phys) (a K : ℝ) (y : Phys)
    (v : ColumnSpace (Λ.supercell l hl) (spectators M l)) : ℝ :=
  E.spectatorForm (greenProjection (Λ.supercell l hl) y) v + centreCharge M c / ‖y - c‖ * ‖v‖ ^ 2 +
    K * countForm (torusBall (Λ.supercell l hl) c (2 * a)) v

/-- The chart column is the column at the projected point. -/
theorem GroundCell.chartColumn_eq (E : GroundCell M l hl) (c x : Phys) :
    E.chartColumn c x = E.column (greenProjection (Λ.supercell l hl) (c + x)) := rfl

/-- On the column at its own point, the shifted form has the count term of `shiftedStress`. -/
theorem GroundCell.shiftedForm_column_count (E : GroundCell M l hl) (c : Phys) (a K : ℝ)
    (y : Phys) :
    E.shiftedForm c a K y (E.column (greenProjection (Λ.supercell l hl) y)) =
      E.spectatorForm (greenProjection (Λ.supercell l hl) y)
          (E.column (greenProjection (Λ.supercell l hl) y)) +
        centreCharge M c / ‖y - c‖ * E.rellichDensity (greenProjection (Λ.supercell l hl) y) +
        K * E.chartCount c a y := rfl

end Cell

end ThermalCrystals.Ground
