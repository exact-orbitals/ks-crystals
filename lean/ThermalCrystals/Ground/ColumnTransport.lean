module

public import ThermalCrystals.Ground.PairTransport
public import ThermalCrystals.Ground.TransportKinetic
public import ThermalCrystals.Ground.LocalNeutrality
public import ThermalCrystals.Ground.FormDomainTagPosition
public import ThermalCrystals.Ground.ChartCentre
public import ThermalCrystals.Ground.TransportNuclearPotential

/-!
# Columns, their transport and the hole energy

A column vector is a vector of the spectators for each level of the ensemble and each spin of the
tag, for a fixed tag position. A flow of the positions transports it (`columnPush`, `columnPull`)
and preserves its measure. Its law, local kinetic energy and density are `columnLaw`,
`columnKinetic` and `IsColumnDensity`, and `HasHole` says that it has no spectator near `c`.
The energy `holeForm` is the spectator form without the constant interaction of the tag with the
nuclei.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff InnerProductSpace

namespace ThermalCrystals.Ground

open Interacting Spectator SmoothMultiplier

namespace Transport

variable {Λ : Lattice}

section Column

variable {n : ℕ}

/-- Transport of the spectator configuration of a column index; level and tag spin are kept. -/
def columnPush (S : Lattice) (c : Phys) (f : Phys → Phys) (p : ColumnIndex n) : ColumnIndex n :=
  (p.1, p.2.1, configPush S c f p.2.2)

/-- Pullback of column vectors along a measure-preserving spectator transport. For the flow
`φ`, the transported column is `columnPull S c (φ (-t)) h v`. -/
def columnPull (S : Lattice) (c : Phys) (f : Phys → Phys)
    (h : MeasurePreserving (columnPush S c f (n := n)) (columnMeasure S n) (columnMeasure S n)) :
    ColumnSpace S n →ₗᵢ[ℂ] ColumnSpace S n :=
  Lp.compMeasurePreservingₗᵢ ℂ _ h

/-- The spectator configuration law `|v|² d(columnMeasure)` pushed to the spectators. Its mass is
`‖v‖²`. -/
def columnLaw (S : Lattice) (v : ColumnSpace S n) : Measure (Fin n → Cell × Fin 2) :=
  ((columnMeasure S n).withDensity fun p => ‖v p‖ₑ ^ 2).map fun p => p.2.2

/-- The kinetic energy `T_U` of a column in the window `U`: the sum over the slices. -/
def columnKinetic (S : Lattice) (U : Set Cell) (v : ColumnSpace S n) : ℝ≥0∞ :=
  ∑' k, ∑ σ : Fin 2, localKinetic S U (columnSlice v k σ)

/-- The column has no spectator in the projected closed ball of radius `r` about `c`. -/
def HasHole (S : Lattice) (c : Phys) (r : ℝ) (v : ColumnSpace S n) : Prop :=
  ∀ᵐ p ∂columnMeasure S n, v p ≠ 0 → electronCount (torusBall S c r) p.2.2 = 0

/-- `ρ` is a one-body spectator density of the column: integrable for the physical cell measure
and `∫ f ρ = ∫ Σ_k f(y_k) |v|²` for every bounded measurable `f`. -/
def IsColumnDensity (S : Lattice) (v : ColumnSpace S n) (ρ : Cell → ℝ) : Prop :=
  Integrable ρ (cellMeasure S) ∧
    ∀ f : Cell → ℝ, Measurable f → (∃ B, ∀ θ, |f θ| ≤ B) →
      ∫ θ, f θ * ρ θ ∂cellMeasure S = ∫ p, (∑ k, f (p.2.2 k).1) * ‖v p‖ ^ 2 ∂columnMeasure S n

end Column

section Form

variable {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- The Coulomb energy of the spectators with the tag at `z`, without the tag–nucleus constant:
spectator pairs, spectator–nucleus attraction and tag–spectator repulsion. -/
def holeCoulomb (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) (G : Cell → ℝ) (z : Cell)
    (q : Fin (spectators M l) → Cell × Fin 2) : ℝ :=
  spectatorCoulomb M l hl G q + ∑ k, G ((q k).1 - z)

/-- **The hole energy**: `spectatorForm` without the tag–nucleus constant
`-Σ_R Z_R G(z - R) ‖v‖²`. That constant is the same for a vector and its transport, because the norm
is preserved, so it cancels in every comparison. Without it the energy is meaningful also for a tag
at a nucleus. -/
def holeForm (E : GroundCell M l hl) (z : Cell)
    (v : ColumnSpace (Λ.supercell l hl) (spectators M l)) : ℝ :=
  columnKinForm v +
    (∫ p, holeCoulomb M l hl E.cell.green z p.2.2 * ‖v p‖ ^ 2
      ∂columnMeasure (Λ.supercell l hl) (spectators M l)) -
    E.groundEnergy * ‖v‖ ^ 2

end Form

section Tests

/-- The spectator Coulomb energy is the pair energy minus the nuclear potential at every
spectator. -/
theorem spectatorCoulomb_eq_pairEnergy_sub {M : NeutralMotif Λ} {l : ℕ} (hl : 1 ≤ l)
    (G : Cell → ℝ) (q : Fin (spectators M l) → Cell × Fin 2) :
    spectatorCoulomb M l hl G q = pairEnergy G q - ∑ k, nuclearPotential M l hl G (q k).1 := rfl

/-- The tagged Coulomb energy is the hole energy minus the nuclear potential at the tag: the
constant that `holeForm` drops. -/
theorem taggedCoulomb_eq_holeCoulomb_sub {M : NeutralMotif Λ} {l : ℕ} (hl : 1 ≤ l)
    (G : Cell → ℝ) (z : Cell) (q : Fin (spectators M l) → Cell × Fin 2) :
    taggedCoulomb M l hl G z q = holeCoulomb M l hl G z q - nuclearPotential M l hl G z := by
  rw [taggedCoulomb_eq_tagPotential_add]
  unfold tagPotential holeCoulomb nuclearPotential
  ring

/-- On the form domain, `holeForm` is `spectatorForm` plus the dropped tag–nucleus constant
`V(z) ‖v‖²`. -/
theorem holeForm_eq_spectatorForm_add {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (z : Cell) (v : ColumnSpace (Λ.supercell l hl) (spectators M l))
    (hv : SpectatorFormDomain E z v) :
    holeForm E z v = E.spectatorForm z v + nuclearPotential M l hl E.cell.green z * ‖v‖ ^ 2 := by
  have hnorm : ‖v‖ ^ 2 = ∫ p, ‖v p‖ ^ 2 ∂columnMeasure (Λ.supercell l hl) (spectators M l) := by
    have h := norm_sq_toLp (Lp.memLp v)
    rwa [Lp.toLp_coeFn] at h
  have hsq : Integrable (fun p => ‖v p‖ ^ 2) (columnMeasure (Λ.supercell l hl) (spectators M l)) :=
    (Lp.memLp v).integrable_norm_pow (p := 2) two_ne_zero
  have hpt : ∀ p : ColumnIndex (spectators M l),
      holeCoulomb M l hl E.cell.green z p.2.2 * ‖v p‖ ^ 2 =
        coulomb M l hl E.cell.green (tagJoin (particles_succ M hl) ((z, p.2.1), p.2.2)) *
            ‖v p‖ ^ 2 + nuclearPotential M l hl E.cell.green z * ‖v p‖ ^ 2 := by
    intro p
    have ht : coulomb M l hl E.cell.green (tagJoin (particles_succ M hl) ((z, 0), p.2.2)) =
        taggedCoulomb M l hl E.cell.green z p.2.2 := rfl
    rw [coulomb_tagJoin_spin, ht, taggedCoulomb_eq_holeCoulomb_sub]
    ring
  unfold holeForm GroundCell.spectatorForm GroundCell.columnCoulombForm
  rw [integral_congr_ae (ae_of_all _ hpt), integral_add hv.coulomb_integrable (hsq.const_mul _),
    integral_const_mul, ← hnorm]
  ring

/-- A spectator transport that preserves the configuration measure lifts to columns. -/
theorem columnPush_measurePreserving {n : ℕ} (S : Lattice) (c : Phys) (f : Phys → Phys)
    (h : MeasurePreserving (configPush S c f (n := n)) (fermionConfigMeasure S n)
      (fermionConfigMeasure S n)) :
    MeasurePreserving (columnPush S c f (n := n)) (columnMeasure S n) (columnMeasure S n) :=
  (MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod h)

end Tests

end Transport

end ThermalCrystals.Ground
