import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Vanishing Taylor jets retain their order under radial dilation -/

noncomputable section

open Set
open scoped ContDiff

namespace ThermalCrystals.Ground

/-- If the ordinary radial derivatives of a Taylor remainder below order `m`
vanish at the centre, every log-radius derivative through order `N` is still of
order `m`. The `A` bound is arbitrary and can be a weighted field amplitude at
a fixed spectator configuration. It controls ordinary derivatives through
`max m N`, so the claim includes Euler orders larger than the vanishing order. -/
def g1_euler_remainder_statement : Prop :=
  ∀ (m N : ℕ) (R A : ℝ), 0 < R → R ≤ 1 → 0 ≤ A →
    ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f →
      (∀ i < m, iteratedDeriv i f 0 = 0) →
      (∀ i ≤ max m N, ∀ r ∈ Icc (0 : ℝ) R, |iteratedDeriv i f r| ≤ A) →
      ∀ j ≤ N, ∀ r ∈ Ioc (0 : ℝ) R,
        |iteratedDeriv j (fun s => f (Real.exp s)) (Real.log r)| ≤
          ((N : ℝ) + 1) ^ j * A * r ^ m

/-- The ordinary Taylor polynomial through degree `m-1` on a fixed ray.
For `m=0` the sum is empty. -/
def g1RayTaylor (m : ℕ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∑ i ∈ Finset.range m, (iteratedDeriv i f 0 / i.factorial) * r ^ i

/-- Subtracting the Taylor polynomial before taking log-radius derivatives
requires ordinary derivative bounds only on the original function. This is the
Taylor cancellation at order `m=k-d` needed in the physical G1 shell. -/
def g1_radial_taylor_remainder_statement : Prop :=
  ∀ (m N : ℕ) (R A : ℝ), 0 < R → R ≤ 1 → 0 ≤ A →
    ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f →
      (∀ i ≤ max m N, ∀ r ∈ Icc (0 : ℝ) R, |iteratedDeriv i f r| ≤ A) →
      ∀ j ≤ N, ∀ r ∈ Ioc (0 : ℝ) R,
        |iteratedDeriv j (fun s => f (Real.exp s) - g1RayTaylor m f (Real.exp s)) (Real.log r)| ≤
          ((N : ℝ) + 1) ^ j * (((m : ℝ) + 1) * A) * r ^ m

end ThermalCrystals.Ground
