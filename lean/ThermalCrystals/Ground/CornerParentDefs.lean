import ThermalCrystals.Ground.AxisBootstrapPhysicalExpansion
import ThermalCrystals.Ground.FactorizedCornerVector
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The corner parent: objects and the Theorem J input

The corner step: W = a − F·D_v − S = o(T⁶) ⇒ u = 0 ⇒ the degree-m coefficient
vanishes (factorized corner).

Conventions. `k = m − 1`, so every order `m = k + 1 ≥ 1` is covered. The chart is AX's
`AxisBootstrap.Chart k = Dim (2k+1) × Dim 1 = ℝ^{2k+3} × ℝ³`, with `r = ‖z.1‖`, `s = ‖z.2‖` and
`T = AxisBootstrap.radius z`. `AxisBootstrap.WeakPoissonOn Ω w (physicalSource Z ζ w g W)` is
`(L_X + L_y) w = g + W` in distributions, `L_X = −Δ_X/2 − Z/r`, `L_y = −Δ_y/2 − ζ/s`. The scalar
is complex, `u, α ∈ ℂ³`. `F·D_v + S` is `FactorizedCorner.vectorSubtraction` with
`n = 2k+3` and `κ = κ_m = Z/(m+1)`.

The only analytic input of the parent is `cornerParent_theoremJ`.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology Asymptotics
namespace ThermalCrystals.Ground
open AxisBootstrap FactorizedCorner

/-- The bilinear pairing `w·y = Σᵢ yᵢ wᵢ` of `w ∈ ℂ³` with `y ∈ ℝ³` (no conjugation), as the
real-linear map that the `FactorizedCorner` vector identities take. -/
def cornerParent_dipole (w : Fin 3 → ℂ) : Space 3 →L[ℝ] ℂ :=
  ∑ i : Fin 3, (EuclideanSpace.proj i : Space 3 →L[ℝ] ℝ).smulRight (w i)

/-- The explicit part of the right-hand side of (35):
`−c_m r²(α−u)·y + c_m κ_m r³(α−u)·y + c_m ζ r² s (α/2−u)·y`, with `c_m = 1/(2m+1)`,
`κ_m = Z/(m+1)`, `m = k+1`. -/
def cornerParent_forcing (k : ℕ) (Z ζ : ℝ) (α u : Fin 3 → ℂ) (z : Chart k) : ℂ :=
  let c : ℝ := (2*(k:ℝ)+3)⁻¹
  let κ : ℝ := Z/((k:ℝ)+2)
  (-c*‖z.1‖^2 + c*κ*‖z.1‖^3) • cornerParent_dipole (α-u) z.2 +
    (c*ζ*‖z.1‖^2*‖z.2‖) • cornerParent_dipole ((1/2:ℂ)•α-u) z.2

/-- **Theorem J, the single analytic input of the parent.**
Over the limiting objects: for `m = k+1 ≥ 1`, `Z ≥ 0`, `ζ > 0`, on the chart
`ball 0 L`, the limit `a = lim Π₁⟨Ξ, a_k⟩` is continuous, X-radial, odd under simultaneous
inversion, has zero axis trace, satisfies `a = o(T⁴)`, and solves (35)
`(L_X + L_y) a = −c_m r²(α−u)·y + c_m κ_m r³(α−u)·y + c_m ζ r² s (α/2−u)·y + ρ` in
distributions with `ρ = o(T⁴)` locally integrable; and the norming `Re u_i ≥ δ₀²/8`. -/
def cornerParent_theoremJ (k : ℕ) (Z ζ L : ℝ) (a ρ : Chart k → ℂ) (α u : Fin 3 → ℂ) (i : Fin 3)
    (δ₀ : ℝ) : Prop :=
  0 ≤ Z ∧ 0 < ζ ∧ 0 < L ∧
  ContinuousOn a (ball 0 L) ∧
  TagRadialOn a (ball 0 L) ∧
  (∀ z ∈ ball (0 : Chart k) L, a (-z) = -a z) ∧
  (∀ y : Dim 1, ‖y‖ < L → a (0, y) = 0) ∧
  (a =o[𝓝 0] fun z => radius z ^ (4:ℝ)) ∧
  LocallyIntegrableOn ρ (ball (0 : Chart k) L) ∧
  (ρ =o[𝓝 0] fun z => radius z ^ (4:ℝ)) ∧
  WeakPoissonOn (ball 0 L) a
    (physicalSource Z ζ a (fun z => cornerParent_forcing k Z ζ α u z + ρ z) 0) ∧
  δ₀ ^ 2 / 8 ≤ (u i).re

/-- `F·D_v + S` with `v = α − u`, as `FactorizedCorner.vectorSubtraction`
(`n = 2k+3`, `κ = Z/(k+2)`). The S2d remainder is `W = a − cornerParent_subtraction …`. -/
def cornerParent_subtraction (k : ℕ) (Z ζ : ℝ) (α u : Fin 3 → ℂ) (z : Chart k) : ℂ :=
  vectorSubtraction (n := 2*k+1+2) Z (Z/((k:ℝ)+2)) ζ (cornerParent_dipole (α-u))
    (cornerParent_dipole u) z.1 z.2

/-- The source of `W` beyond `ρ`: minus the remainder of `FactorizedCorner.vector_source_remainder`,
`c r²(e−1+ζs/2) v·y − cκ r³(e−1) v·y + (ZB r⁴ + ζ²F/8) e v·y + (Z/r + ζ/s) S`,
`e = e^{−ζs/2}`. It contains the weighted pole term `−Zζ s⁵ (u·y)/(360 r)`. -/
def cornerParent_source (k : ℕ) (Z ζ : ℝ) (α u : Fin 3 → ℂ) (z : Chart k) : ℂ :=
  let n := 2*k+1+2
  let κ : ℝ := Z/((k:ℝ)+2)
  let r := ‖z.1‖
  let s := ‖z.2‖
  let e := dipoleFactor ζ s
  (leading n*r^2*(e-1+ζ*s/2) - leading n*κ*r^3*(e-1) +
      (Z*quintic n Z κ*r^4+ζ^2/8*radialFactor n Z κ r)*e) • cornerParent_dipole (α-u) z.2 +
    ((Z/r+ζ/s)*correction n ζ r s) • cornerParent_dipole u z.2

theorem cornerParent_dipole_apply (w : Fin 3 → ℂ) (y : Space 3) :
    cornerParent_dipole w y = ∑ i : Fin 3, (y i : ℂ) * w i := by
  simp [cornerParent_dipole, Complex.real_smul]

theorem cornerParent_dipole_single (w : Fin 3 → ℂ) (i : Fin 3) :
    cornerParent_dipole w (EuclideanSpace.single i 1) = w i := by
  rw [cornerParent_dipole_apply]
  simp [apply_ite (fun t : ℝ => (t : ℂ)), ite_mul]

end ThermalCrystals.Ground
