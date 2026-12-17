import ThermalCrystals.Ground.G1EulerRemainderStatements
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! # Receiver-differentiated Taylor shell bounds for the selected pair -/

noncomputable section
open Set Metric
open scoped ContDiff

universe u

namespace ThermalCrystals.Ground

/-- On an open cleared chart, bounds for the positive-order Green tensors
imply the full Euler remainder of the selected pair's receiver tensor. No
bound on the absolute Green value is needed. -/
def g1_pair_receiver_taylor_budget_statement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {U : Set E},
    IsOpen U → ContDiffOn ℝ ∞ F U → ∀ (b u : E) {k : ℕ} (v : Fin k → E),
    (∀ i, ‖v i‖ ≤ 1) → ‖u‖ ≤ 1 → ∀ (m N : ℕ) {R T C : ℝ},
    0 < R → R ≤ 1 → R < T → 0 ≤ C →
    (∀ t ∈ ball (0 : ℝ) T, b + t • u ∈ U) →
    (∀ i, 1 ≤ i → i ≤ k + max 1 (max m N) →
      ∀ t ∈ Icc (0 : ℝ) R, ‖iteratedFDeriv ℝ i F (b + t • u)‖ ≤ C) →
    let f := fun t : ℝ => iteratedFDeriv ℝ k F (b + t • u) v - iteratedFDeriv ℝ k F b v
    ∀ j ≤ N, ∀ r ∈ Ioc (0 : ℝ) R,
      |iteratedDeriv j (fun s => f (Real.exp s) - g1RayTaylor m f (Real.exp s)) (Real.log r)| ≤
        ((N : ℝ) + 1) ^ j * (((m : ℝ) + 1) * C) * r ^ m

end ThermalCrystals.Ground
