module

public import ThermalCrystals.Ground.ColumnChartCoordinates
public import ThermalCrystals.Ground.SphericalHarmonicComplete
public import ThermalCrystals.Ground.OneHoleMask
public import ThermalCrystals.Ground.GroundEstimates
public import ThermalCrystals.Ground.BallCover
public import ThermalCrystals.Ground.CountMoment

/-!
# Annular moments and masses in small balls

The test functions are `η(|ξ|) Y_a(ξ)`, where `Y_a` is the restriction of the solid harmonic
`sphHarm m a` to the unit sphere. The scale of the balls about the nucleus is called `ρ`.
`M_j(r)` is the mass of the density about the nucleus with a Gaussian weight of width `r`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal InnerProductSpace ContDiff Laplacian

namespace ThermalCrystals.Ground

open Interacting Spectator ColumnChart

variable {Λ : Lattice}

/-- The spherical harmonic `Y_a`, as a function of the direction `x/|x|`. -/
def sphHarmDirection (m : ℕ) (a : Fin (2 * m + 1)) (x : Phys) : ℝ :=
  sphHarm m a (‖x‖⁻¹ • x)

/-- The test function `ψ_a(ξ) = η(|ξ|) Y_a(ξ)`. -/
def annularMomentTest (m : ℕ) (η : ℝ → ℝ) (a : Fin (2 * m + 1)) (x : Phys) : ℂ :=
  ((η ‖x‖ * sphHarmDirection m a x : ℝ) : ℂ)

/-- The annular moment `r⁻ᵐ ∫ ψ_a(ξ) F_j(c + rξ) dξ`. -/
def GroundSequence.annularMoment {M : NeutralMotif Λ} (G : GroundSequence M) (c : Phys)
    (m : ℕ) (η : ℝ → ℝ) (j : ℕ) (a : Fin (2 * m + 1)) (r : ℝ) :
    ColumnSpace (Λ.supercell (G.size j) (G.size_pos j)) (spectators M (G.size j)) :=
  (((r ^ m)⁻¹ : ℝ) : ℂ) •
    ∫ x, annularMomentTest m η a x • (G.ensemble j).chartColumn c (r • x)

/-- The quotient `M_j(r) / r^(3+2m)` of the Gaussian mass. -/
def GroundSequence.massQuotient {M : NeutralMotif Λ} (G : GroundSequence M) (c : Phys)
    (m : ℕ) (j : ℕ) (r : ℝ) : ℝ :=
  G.mass c j r / r ^ (3 + 2 * m)

/-- The quotient `M(r) / r^(3+2m)` for the limit density. -/
def limitMassQuotient (Λ : Lattice) (n : Cell → ℝ) (c : Phys) (m : ℕ) (r : ℝ) : ℝ :=
  densityGaussMass Λ n c r / r ^ (3 + 2 * m)

/-- The integral `∫₀^∞ t^(m+2) η(t) dt`. -/
def radialNormalization (m : ℕ) (η : ℝ → ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), t ^ (m + 2) * η t

/-- The energy `e_j(t) = t² / M_j(t) ∫_{B_t} W_j`. -/
def GroundSequence.heldEnergy {M : NeutralMotif Λ} (G : GroundSequence M) (c : Phys)
    (ρ K : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  t ^ 2 / G.mass c j t *
    ∫ x in ball (0 : Phys) t, (G.ensemble j).shiftedStress c ρ K (c + x)

/-- The constant in the lower bound for the energy with one electron held near a nucleus. -/
def heldNucleusConst : ℝ := Classical.choose nuclear_form_lower

end ThermalCrystals.Ground
