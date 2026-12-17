import ThermalCrystals.Ground.G1PhysicalShellLiftStatements
import ThermalCrystals.Ground.GenericConormalWeak
import ThermalCrystals.Ground.LogShellWeakDerivative
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! # Log-radius weak derivatives of the G1 cutoff lift -/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff

universe u

namespace ThermalCrystals.Ground

/-- The entire smooth factor in the lifted coefficient, written in log radius.
The transverse cutoff is held constant during log differentiation. -/
def g1LogScalar (k : ℕ) (κ : ℝ) (ξ : ℝ → ℝ) (χ : ℝ) (s : ℝ) : ℝ :=
  (-(ξ (Real.exp s) * Real.exp (κ * Real.exp s)) * χ) * (Real.exp s)⁻¹ ^ k

/-- The actual Euler derivatives of the normalized gauged coefficient, written
in terms of the raw projected physical dilation words. -/
def g1LogLiftTower {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (k : ℕ) (a : Fin (2 * k + 1)) (κ : ℝ) (ξ : ℝ → ℝ) (χ : ℝ)
    (u : ℕ → Phys → H) (j : ℕ) (s : ℝ) : H :=
  ∑ i ∈ Finset.range (j + 1),
    ((j.choose i : ℝ) * iteratedDeriv (j - i) (g1LogScalar k κ ξ χ) s) •
      angCoeff ⟨k, a⟩ (u i) (Real.exp s)

/-- Weak dilation rows transfer to the log-radius tower of the actual lift. The
local integrability of the projected inputs is supplied by shell estimates. -/
def g1_log_lift_tower_statement : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (k N : ℕ) (a : Fin (2 * k + 1)) (κ R : ℝ), 0 < R →
    ∀ (ξ : ℝ → ℝ), ContDiff ℝ ∞ ξ → ∀ (χ : ℝ) (u : ℕ → Phys → H),
    (∀ j ≤ N, LocallyIntegrableOn (u j) (ball 0 R \ {0}) volume) →
    (∀ j ≤ N, LocallyIntegrableOn (fun s => angCoeff ⟨k, a⟩ (u j) (Real.exp s))
      (Iio (Real.log R))) →
    (∀ j < N, ColumnEngine.ConormalGenerator.dilation.WeakDerivativeOn (ball 0 R \ {0})
      (u j) (u (j + 1))) →
    ∀ j < N, HasLogShellDerivativeOn (Iio (Real.log R))
      (g1LogLiftTower k a κ ξ χ u j) (g1LogLiftTower k a κ ξ χ u (j + 1))

end ThermalCrystals.Ground
