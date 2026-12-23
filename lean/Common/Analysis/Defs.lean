module

public import Common.H1

/-! # Test functions, the Kato class and configurations of particles -/

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal InnerProductSpace Laplacian

@[expose] public noncomputable section

namespace CoulombSystems

open RealAnalysis.WeakGradient RealAnalysis.H1

/-- Smooth compactly supported real test functions whose support lies in the open set `U`.
`testFns univ` is `C_c^∞(ℝ³)`. -/
def testFns (U : Set R3) : Set (R3 → ℝ) :=
  {ζ | ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ U}

/-- The global Kato class `K₃`: `v` is measurable and the Newton-weighted mass of `|v|` on small
balls tends to zero uniformly in the centre. The mass is a lower integral, so it is defined for
every measurable `v`. -/
def Kato (v : R3 → ℝ) : Prop :=
  AEStronglyMeasurable v vol3 ∧
  ∀ ε > (0 : ℝ), ∃ r > (0 : ℝ), ∀ x : R3,
    ∫⁻ y in Metric.ball x r, ENNReal.ofReal (|v y| / dist x y) ≤ ENNReal.ofReal ε

/-- `g` is the distributional Laplacian of the locally integrable `ρ`:
`∫ ρ Δφ = ∫ g φ` for every test function `φ`. -/
def IsDistLaplacian (ρ g : R3 → ℝ) : Prop :=
  LocallyIntegrable ρ vol3 ∧ LocallyIntegrable g vol3 ∧
    ∀ φ ∈ testFns univ, ∫ x, ρ x * Δ φ x = ∫ x, g x * φ x

end CoulombSystems
