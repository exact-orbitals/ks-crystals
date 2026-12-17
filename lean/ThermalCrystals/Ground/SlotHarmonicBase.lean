import ThermalCrystals.Ground.NuclearFormBound
import ThermalCrystals.Ground.FrequencyCountBound
import ThermalCrystals.Ground.TagKineticUniform
import ThermalCrystals.Ground.ColumnGaussRellich
import ThermalCrystals.Ground.ColumnChartGradient
import ThermalCrystals.Ground.GaussianFrequencyDerivative
import ThermalCrystals.Ground.ColdPhysicalLimit
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# Shared objects for slot harmonicity and positive degree

Definitions shared by the slot harmonicity and positive degree modules.

* Copies of the harmonic-tangent interface definitions `Space`, `IsTest`, `pairForm` in the
  namespace `ThermalCrystals.Ground.SlotHarmonic`. `IsTest` asks for `ContDiff ℝ ∞` (smooth).
* The tagged column in chart coordinates, its scaled form normalized by the finite-volume Gaussian
  mass, the column `(K_spec + V_z - E₀) F(z)`, and the shifted form `W^K_y[v]` on any vector.
* The `ℓ²` sum of the column spaces of a ground sequence, the tangent family in it, and tangent
  diagonals.
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal InnerProductSpace ContDiff Laplacian

namespace ThermalCrystals.Ground.SlotHarmonic

/-- `Space`. It is definitionally `Phys`. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- `IsTest`: smooth (`∞`) and compactly supported. -/
def IsTest (φ : Space → ℂ) : Prop := ContDiff ℝ ∞ φ ∧ HasCompactSupport φ

/-- `pairForm`: `Λ[F](φ, h) = ⟪∫ h F, ∫ φ F⟫`. -/
def pairForm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : Space → H) (φ h : Space → ℂ) : ℂ :=
  ⟪∫ x, h x • F x, ∫ x, φ x • F x⟫_ℂ

/-- The second slot is the conjugate of the first with the roles swapped. -/
theorem pairForm_swap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (F : Space → H) (φ h : Space → ℂ) :
    pairForm F h φ = starRingEnd ℂ (pairForm F φ h) := by
  unfold pairForm
  exact (inner_conj_symm _ _).symm

end ThermalCrystals.Ground.SlotHarmonic

namespace ThermalCrystals.Ground

open PhysicalBoundary PhysicalSpectator SlotHarmonic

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

/-- The shifted form `W^K_y[v] = 𝔳_y[v] + (Z/|y - c|)‖v‖² + K ⟨v, (1 + N_U)² v⟩` at the receiver
`y`, on an arbitrary column vector `v`. -/
def GroundCell.shiftedForm (E : GroundCell M l hl) (c : Phys) (a K : ℝ) (y : Phys)
    (v : ColumnSpace (Λ.supercell l hl) (spectators M l)) : ℝ :=
  E.spectatorForm (greenProjection (Λ.supercell l hl) y) v + centreCharge M c / ‖y - c‖ * ‖v‖ ^ 2 +
    K * countForm (radialCoreBall (Λ.supercell l hl) c (2 * a)) v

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

section Sequence

variable {M : NeutralMotif Λ}

/-- The common Hilbert space of the columns of a ground sequence: the `ℓ²` sum of the column
spaces of its members. -/
abbrev GroundSequence.ColumnHilbert (G : GroundSequence M) :=
  lp (fun j => ColumnSpace (Λ.supercell (G.size j) (G.size_pos j)) (spectators M (G.size j))) 2

/-- The tangent family `F_i*` for radii `r i` and the diagonal `j i`: the scaled column of the
member `j i`, placed in slot `j i` of the common Hilbert space. -/
def GroundSequence.tangentColumn (G : GroundSequence M) (c : Phys) (r : ℕ → ℝ) (j : ℕ → ℕ)
    (i : ℕ) (ξ : Space) : G.ColumnHilbert :=
  lp.single 2 (j i) ((G.ensemble (j i)).scaledColumn c (r i) ξ)

/-- A tangent diagonal: radii `r i ↓ 0`, indices `j i → ∞`, and the frequencies of the members
converge to `ℓ` at every fixed scaled radius. -/
structure GroundSequence.TangentDiagonal (G : GroundSequence M) (c : Phys) (ℓ : ℝ)
    (r : ℕ → ℝ) (j : ℕ → ℕ) : Prop where
  index_tendsto : Tendsto j atTop atTop
  radius_pos : ∀ i, 0 < r i
  radius_tendsto : Tendsto r atTop (𝓝 0)
  freq_tendsto : ∀ s > (0 : ℝ), Tendsto (fun i => G.freq c (j i) (s * r i)) atTop (𝓝 ℓ)

end Sequence

end ThermalCrystals.Ground
