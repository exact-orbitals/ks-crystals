import ThermalCrystals.Defs

/-!
# The Bloch Fermi–Dirac inverse for positive `W^{2,p}` densities

**Statement (R1).** Fix a lattice, `β > 0` and `3/2 < p < ∞`. Let `ρ` be a periodic density with
a positive floor, bounded, and in `W^{2,p}` of the cell. Then there is one periodic Kato potential
`v ∈ L^{p₀}`, `p₀ = min(p, 2)`, whose Brillouin-zone-averaged Fermi–Dirac density at chemical
potential `0` is `ρ` (R1 existence). Two Kato potentials that represent the same bounded positive
density, at chemical potentials `μ` and `μ'`, satisfy `v − μ = w − μ'` almost everywhere
(R1 uniqueness).

This file states R1 existence and R1 uniqueness, splits existence into nodes, and proves that the
nodes imply R1 existence. The nodes are hypotheses here.

The node `Prop`s below are families in `β` and `p`. They are claimed (and are true) only in the
range `0 < β`, `3/2 < p`; for example `NodeApprox` fails for `p ≤ 3/2`, where
`W^{2,p}` does not embed in continuous functions.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace ThermalCrystals

/-- `p₀ = min(p, 2)`. -/
def p0 (p : ℝ) : ℝ := min p 2

/-- Exponent `q/2 = 3 p₀ / (2 (3 − p₀))` of the residual `v − Δρ/(4ρ)`. -/
def residExp (p : ℝ) : ℝ≥0∞ := ENNReal.ofReal (3 * p0 p / (2 * (3 - p0 p)))

/-- Hypotheses of R1 on the target density. -/
structure R1Target (L : Lattice) (p : ℝ) (ρ : Cell → ℝ) : Prop where
  floor : ∃ m > (0 : ℝ), ∀ᵐ θ ∂μcell, m ≤ ρ θ
  bounded : MemLp ρ ∞ μcell
  w2p : InW2p L (ENNReal.ofReal p) ρ

/-- **R1 existence.** -/
def R1Existence (L : Lattice) (β p : ℝ) : Prop :=
  ∀ ρ, R1Target L p ρ →
    ∃ v : Cell → ℝ, Kato L v ∧ MemLp v (ENNReal.ofReal (p0 p)) μcell ∧
      Nonempty (BlochFDRep L β 0 v ρ)

/-- **R1 uniqueness**, up to the chemical-potential gauge. -/
def R1Uniqueness (L : Lattice) (β : ℝ) : Prop :=
  ∀ (ρ v w : Cell → ℝ) (μ μ' : ℝ),
    (∃ m > (0 : ℝ), ∀ᵐ θ ∂μcell, m ≤ ρ θ) → MemLp ρ ∞ μcell →
    Kato L v → Kato L w → Nonempty (BlochFDRep L β μ v ρ) → Nonempty (BlochFDRep L β μ' w ρ) →
    (fun θ => v θ - μ) =ᵐ[μcell] fun θ => w θ - μ'

/-! ## First split of R1 existence -/

/-- Data of a smooth approximation of an R1 target: smooth `ρⱼ` with common bounds
`m ≤ ρⱼ ≤ M`, Laplacians bounded by `K` in `Lᵖ`, `ρⱼ → ρ` uniformly and `Δρⱼ → Δρ` in `L^{p₀}`. -/
structure SmoothApprox (L : Lattice) (p : ℝ) (ρ : Cell → ℝ) where
  m : ℝ
  M : ℝ
  K : ℝ
  m_pos : 0 < m
  ρs : ℕ → Cell → ℝ
  gs : ℕ → Cell → ℝ
  g : Cell → ℝ
  lap : IsLaplacian L ρ g
  smooth : ∀ j, IsSmoothCell (ρs j)
  lap_j : ∀ j, IsLaplacian L (ρs j) (gs j)
  bounds : ∀ j θ, m ≤ ρs j θ ∧ ρs j θ ≤ M
  lap_bound : ∀ j, eLpNorm (gs j) (ENNReal.ofReal p) μcell ≤ ENNReal.ofReal K
  unif : Tendsto (fun j => eLpNorm (fun θ => ρs j θ - ρ θ) ∞ μcell) atTop (𝓝 0)
  lap_conv : Tendsto (fun j => eLpNorm (fun θ => gs j θ - g θ) (ENNReal.ofReal (p0 p)) μcell)
    atTop (𝓝 0)

/-- **Node R1.1 (approximation).** Every R1 target has a smooth approximation. Classical
(periodic mollification), but not free: uniform convergence needs the embedding
`W^{2,p} ⊂ C⁰` for `p > 3/2` on the cell, and `L^p` bounds for convolution on the torus. -/
def NodeApprox (L : Lattice) (p : ℝ) : Prop :=
  ∀ ρ, R1Target L p ρ → Nonempty (SmoothApprox L p ρ)

/-- **Node R1.2 (mesh-uniform finite inverse).** For smooth targets with common bounds there is,
on every Γ-centred grid, a Kato potential whose grid-averaged Fermi–Dirac density is the target,
and its residual `v − Δρ/(4ρ)` is bounded in `L^{q/2}` uniformly in the target and the grid.
The node asks for uniformity over the whole class
fixed by `(m, M, K)`. -/
def NodeMeshUniform (L : Lattice) (β p : ℝ) : Prop :=
  ∀ m M K : ℝ, 0 < m → ∃ C : ℝ, ∀ ρ g : Cell → ℝ,
    IsSmoothCell ρ → IsLaplacian L ρ g → (∀ θ, m ≤ ρ θ ∧ ρ θ ≤ M) →
    eLpNorm g (ENNReal.ofReal p) μcell ≤ ENNReal.ofReal K →
    ∀ G : ℕ, 0 < G → ∃ v : Cell → ℝ, Kato L v ∧ Nonempty (GridFDRep L β 0 v ρ G) ∧
      eLpNorm (fun θ => v θ - g θ / (4 * ρ θ)) (residExp p) μcell ≤ ENNReal.ofReal C

/-- **Node R1.3 (passage to the continuum).** A smooth approximation whose grid inverses have
uniformly bounded residuals yields an exact Brillouin-zone inverse for the target, with
`v ∈ L^{p₀}` Kato. -/
def NodePassage (L : Lattice) (β p : ℝ) : Prop :=
  ∀ ρ, R1Target L p ρ → ∀ A : SmoothApprox L p ρ, ∀ C : ℝ,
    (∀ j, ∀ G : ℕ, 0 < G → ∃ v : Cell → ℝ, Kato L v ∧ Nonempty (GridFDRep L β 0 v (A.ρs j) G) ∧
      eLpNorm (fun θ => v θ - A.gs j θ / (4 * A.ρs j θ)) (residExp p) μcell
        ≤ ENNReal.ofReal C) →
    ∃ v : Cell → ℝ, Kato L v ∧ MemLp v (ENNReal.ofReal (p0 p)) μcell ∧
      Nonempty (BlochFDRep L β 0 v ρ)

/-- The three nodes imply R1 existence. -/
theorem r1Existence_of_nodes {L : Lattice} {β p : ℝ} (hA : NodeApprox L p)
    (hM : NodeMeshUniform L β p) (hP : NodePassage L β p) : R1Existence L β p := by
  intro ρ hρ
  obtain ⟨A⟩ := hA ρ hρ
  obtain ⟨C, hC⟩ := hM A.m A.M A.K A.m_pos
  exact hP ρ hρ A C fun j G hG =>
    hC (A.ρs j) (A.gs j) (A.smooth j) (A.lap_j j) (A.bounds j) (A.lap_bound j) G hG

end ThermalCrystals
