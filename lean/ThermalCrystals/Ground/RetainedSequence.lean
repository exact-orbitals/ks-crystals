module

public import ThermalCrystals.Ground.NuclearCutoffDefs
public import ThermalCrystals.Ground.OneHoleForm
public import ThermalCrystals.Ground.TwoHoleLiftForms

/-! # A sequence whose contact at a second nucleus does not tend to zero -/

@[expose] public noncomputable section

open Filter Topology Metric Set

namespace ThermalCrystals.Ground

open Interacting

variable {Λ : Lattice}

/-- A sequence of ground cells whose traces of degree at most `q` at `c` tend to zero for every
width of the hole, and whose contact at the nucleus `p` does not tend to zero: the squared norm of
the trace of degree `q + 1` with one electron held at that nucleus and the others outside the balls
of radius `ρ`. -/
structure RetainedSequence (M : NeutralMotif Λ) (c : Phys) where
  seq : GroundSequence M
  two : ∀ j, 2 ≤ M.q * seq.size j ^ 3
  hn : ∀ j, spectators M (seq.size j) = (spectators M (seq.size j) - 1) + 1
  q : ℕ
  a : ℕ → Fin (2 * (q + 1) + 1)
  ρ_c : ℝ
  centre : OneHoleCentre M c ρ_c (centreCharge M c)
  δ : ℝ
  δ_pos : 0 < δ
  lower : ∀ σ > (0 : ℝ), ∀ d < q + 1, ∀ b : Fin (2 * d + 1),
    Tendsto (fun j => ‖oneHoleMaskedTrace (seq.ensemble j) c (centreCharge M c) σ d b‖)
      atTop (𝓝 0)
  rcut : ℝ
  cut_pos : 0 < rcut
  cut_chart : 2 * rcut ≤ ρ_c
  cut_hole : 2 * rcut ≤ oneHolePhysRadius Λ δ
  p : (_ : M.Site) × (Fin 3 → ℤ)
  ne_centre : crystalNucleus M p ≠ c
  ρ : ℝ
  ρ_pos : 0 < ρ
  failed : ¬ Tendsto (fun j =>
    cutoffSecondElectronDensity (Λ.supercell (seq.size j) (seq.size_pos j)) (hn j) cut_pos c
      (crystalNucleus M p) ρ (seq.size j)
      (oneHoleMaskedTrace (seq.ensemble j) c (centreCharge M c) δ (q + 1) (a j))) atTop (𝓝 0)

end ThermalCrystals.Ground
