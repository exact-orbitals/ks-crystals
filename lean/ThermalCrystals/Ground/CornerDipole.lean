module

public import ThermalCrystals.Ground.AxisBootstrapAxialInjectivity
public import ThermalCrystals.Ground.NaturalPowerLaplacian
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Order.Filter.AtTopBot.Basic
public import ThermalCrystals.Defs

/-!
# The dipole at a double corner

Here `X ∈ ℝ^{2k+3}` and `y ∈ ℝ³`, the point `(X, y)` has the radius `T`, and `m = k + 1`. Near the
origin the coefficient of degree `m` of the wave function is `F·D_v + S + o(T⁶)`, where the vector
`u ∈ ℂ³` in the leading part enters through the linear function `y ↦ Σᵢ yᵢ uᵢ`
(`corner_dipole`).
-/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology Asymptotics
namespace ThermalCrystals.Ground
open AxisBootstrap FactorizedCorner

/-- The linear function `y ↦ Σᵢ yᵢ wᵢ` on `ℝ³`, for `w ∈ ℂ³`, without complex conjugation. -/
def corner_dipole (w : Fin 3 → ℂ) : Euclid 3 →L[ℝ] ℂ :=
  ∑ i : Fin 3, (EuclideanSpace.proj i : Euclid 3 →L[ℝ] ℝ).smulRight (w i)

/-- The value of the linear function at `y`. -/
theorem corner_dipole_apply (w : Fin 3 → ℂ) (y : Euclid 3) :
    corner_dipole w y = ∑ i : Fin 3, (y i : ℂ) * w i := by
  simp [corner_dipole, Complex.real_smul]

theorem corner_dipole_single (w : Fin 3 → ℂ) (i : Fin 3) :
    corner_dipole w (EuclideanSpace.single i 1) = w i := by
  rw [corner_dipole_apply]
  simp [apply_ite (fun t : ℝ => (t : ℂ)), ite_mul]

variable {k : ℕ}

theorem fst_le_radius (z : Chart k) : ‖z.1‖ ≤ radius z := by
  have h := Real.abs_le_sqrt (show ‖z.1‖^2 ≤ ‖z.1‖^2 + ‖z.2‖^2 by nlinarith [sq_nonneg ‖z.2‖])
  rwa [abs_of_nonneg (norm_nonneg _)] at h

theorem snd_le_radius (z : Chart k) : ‖z.2‖ ≤ radius z := by
  have h := Real.abs_le_sqrt (show ‖z.2‖^2 ≤ ‖z.1‖^2 + ‖z.2‖^2 by nlinarith [sq_nonneg ‖z.1‖])
  rwa [abs_of_nonneg (norm_nonneg _)] at h

end ThermalCrystals.Ground
