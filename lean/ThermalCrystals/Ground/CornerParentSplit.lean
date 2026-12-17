import ThermalCrystals.Ground.CornerParentDefs

/-!
# The corner parent: the split Laplacian of a chart function

`cornerParent_splitLaplacian w z = Δ_X w(·, y)(X) + Δ_y w(X, ·)(y)` at `z = (X, y)`, with
Mathlib's Laplacian in each Euclidean factor. Node S2d.1 is reduced to the Green identity
`∫ Δφ · (F·D_v + S) = ∫ φ · cornerParent_splitLaplacian (F·D_v + S)` against chart tests.
-/

noncomputable section
open InnerProductSpace
open scoped Laplacian
namespace ThermalCrystals.Ground
open AxisBootstrap FactorizedCorner

/-- The classical joint Laplacian `Δ_X + Δ_y` of a function on the chart, computed in each
Euclidean factor separately (Mathlib's `Δ`). Off the two axes it is the Laplacian of the chart;
on the axes it is only a pointwise value and is not used. -/
def cornerParent_splitLaplacian {k : ℕ} (w : Chart k → ℂ) (z : Chart k) : ℂ :=
  (Δ (fun x : Space (2*k+1+2) => w (x, z.2))) z.1 + (Δ (fun y : Space 3 => w (z.1, y))) z.2

end ThermalCrystals.Ground
