module

public import ThermalCrystals.Ground.GroundColumn
public import ThermalCrystals.Ground.UniformDensityLimit
public import ThermalCrystals.Ground.Occupation
public import ThermalCrystals.KatoLp

/-!
# A positive lower bound at a point from sequences

The ground-state densities of all large supercells have a common positive lower bound at a point,
unless some sequence of them tends to zero there.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace ThermalCrystals.Ground

open Interacting

variable {Λ : Lattice}

/-- The positions of the nuclei in the unit cell, in reduced coordinates. -/
def motifSites (M : NeutralMotif Λ) : Set Cell :=
  Set.range fun a : M.Site => toCell (toCoord Λ (M.site a))

theorem motifSites_finite (M : NeutralMotif Λ) : (motifSites M).Finite := by
  have := M.fintypeSite
  exact Set.finite_range _

/-- If no sequence of ground-state densities tends to zero at the point `c`, then the ground-state
densities of all large supercells have a common positive lower bound at `c`. -/
theorem exists_floor_of_no_zero (M : NeutralMotif Λ) (c : Cell)
    (h : ∀ G : GroundSequence M, ¬ Tendsto (fun j => G.density j c) atTop (𝓝 0)) :
    ∃ b > (0 : ℝ), ∃ L₀ : ℕ, ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l →
      ∀ (E : GroundCell M l hl) (u : Cell → ℝ), E.IsDensity u → b ≤ u c := by
  by_contra hn
  simp only [not_exists, not_and, not_forall, not_le] at hn
  have pick (j : ℕ) := hn (1 / ((j : ℝ) + 1)) (by positivity) j
  choose l hl hj E u hu hlt using pick
  let G : GroundSequence M :=
    { size := l
      size_pos := hl
      size_tendsto := tendsto_atTop_mono hj tendsto_id
      ensemble := E
      density := u
      isDensity := hu }
  apply h G
  apply squeeze_zero (fun j => (hu j).2.1 c) (fun j => (hlt j).le)
  exact tendsto_one_div_add_atTop_nhds_zero_nat

end ThermalCrystals.Ground
