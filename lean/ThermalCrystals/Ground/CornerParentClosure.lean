import ThermalCrystals.Ground.CornerParentGreen
import ThermalCrystals.Ground.CornerParentGreenIdentity

/-!
# The corner parent with Theorem J as its only input

`cornerParent_green_identity` (CornerParentGreenIdentity.lean) proves the Green identity across
both axes that `CornerParentGreen.lean` takes as `hG`. Supplying it closes node S2d.1, the nodes
that use it (S2d.2, S2d.6), the parent and the degree-m coefficient statement. The only remaining
input is `cornerParent_theoremJ`, which is not proved here.
-/

noncomputable section
open MeasureTheory Metric Set Filter InnerProductSpace
open scoped Topology Asymptotics Laplacian ContDiff
namespace ThermalCrystals.Ground
open AxisBootstrap FactorizedCorner

variable {k : ℕ}

/-- **Corner parent.** Theorem J forces `u = 0` and `δ₀ = 0`; in particular the (I-test)
with `δ₀ > 0` is contradictory. -/
theorem cornerParent_dipole_eq_zero {Z ζ L : ℝ} {a ρ : Chart k → ℂ} {α u : Fin 3 → ℂ}
    {i : Fin 3} {δ₀ : ℝ} (hJ : cornerParent_theoremJ k Z ζ L a ρ α u i δ₀) :
    u = 0 ∧ δ₀ = 0 :=
  cornerParent_dipole_eq_zero_of_green cornerParent_green_identity hJ


end ThermalCrystals.Ground
