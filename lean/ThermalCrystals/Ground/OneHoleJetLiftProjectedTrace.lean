import ThermalCrystals.Ground.OneHoleJetLiftProjectedRadial

/-! # Projection of the signed physical trace on the original chart

A compact representative of (1 − Z/r − Δ/2)u with one weak derivative
suffices. The same quarter-width signed increment supplies both lifted
cutoffs. The projection acts on the physical equation and never on a
translated copy of the mode.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace ContDiff
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal

namespace LiftRegularity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]

def oneHoleProjectionBudget (d : ℕ) (Z R D B T : ℝ) : ℝ :=
  let κ := oneHoleCuspRate Z d
  let U := oneHoleTraceGradientCost d κ R D T
  Real.sqrt 2 * (Real.sqrt 2 * oneHoleProjectedCost (2*d+3) κ R D B U) +
    oneHoleSignedCommCost R D B

/-- The weak trace determines the lifted kinetic term. B is the padded
Hessian cost and T is an H¹ bound for the physical trace source. -/
theorem oneHole_projected_of_trace {Z R D B T : ℝ} (hZ : 0 ≤ Z) (hR : 0 < R)
    (u f : Column 3 H) (du : Fin 3 → Column 3 H)
    (weak : HasHilbertWeakGradientN u (fun i => du i)) (law : OneHoleTagTrace Z R u f du)
    (mass : ‖f‖ ≤ T) (grad : OneHoleGradient f T)
    (d : ℕ) (a : Fin (2*d+1)) (χ ψ φ : Cutoff (2*d+3))
    (plateau : ∀ X ∈ ball (0 : PartialWaveSpace d) R, ⇑χ =ᶠ[𝓝 X] fun _ => 1)
    (outer : tsupport (⇑ψ) ⊆ ball 0 R) (inside : tsupport (⇑φ) ⊆ ball 0 R)
    (flat : ∀ x ∈ tsupport (⇑φ), ⇑ψ =ᶠ[𝓝 x] fun _ => 1)
    (cap : OneHoleCutBudget φ D) (dcap : ∀ i, OneHoleCutBudget (cutDeriv i φ) D) :
    let κ := oneHoleCuspRate Z d
    let P := fun v : Column 3 H => cuspSourceColumn κ χ (jetColumn (normalizedRealMode d a v))
    OneHoleHessian (cutColumn ψ (P u)) B →
    ∀ p q, OneHoleHessianRows (cutColumn ψ (P u)) p → OneHoleHessianRows (cutColumn φ (P u)) q →
      ∀ i j k : Fin (2*d+3), ∀ h : ℝ,
        ‖cutColumn φ (difference (EuclideanSpace.single k 1) h (p i j))‖ ≤
          oneHoleProjectionBudget d Z R D B T := by
  intro κ P pad p q hp hq i j k h
  obtain ⟨w,base,same⟩ := oneHole_gauge_of_tag_trace Z hR u f du weak law d a χ plateau
  rw [same ψ outer] at pad hp
  rw [same φ inside] at hq
  obtain ⟨ds,ws,cs⟩ := oneHole_projected_gradient d a hZ χ φ plateau inside cap f mass grad
  exact oneHole_projected_interior w _ hR base ψ φ outer inside flat cap dcap pad p q hp hq i j k h
    (oneHole_projected_source (by omega : 2 < 2*d+3) w κ (P f) hR ψ φ outer flat cap dcap
      pad ds ws cs k h)

end LiftRegularity
end ThermalCrystals.Ground
