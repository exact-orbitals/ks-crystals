import ThermalCrystals.Defs

/-!
# Mass bounds from the signed radial Ward estimate

The fields are functions of physical coordinates. A single estimate for every
physical center gives the same constants at nuclei and across cell seams.
-/

open MeasureTheory Filter Set Topology Matrix
open scoped MatrixOrder

noncomputable section

namespace ThermalCrystals
namespace WardMass

abbrev Stress := Matrix (Fin 3) (Fin 3) ℝ

/-- The uncut regularized distance in the core of the test. -/
def radius (r : ℝ) (z : Phys) : ℝ := Real.sqrt (‖z‖ ^ 2 + r ^ 2)

/-- On the core, the Hessian of the uncut regularized distance. -/
def hessian (r : ℝ) (z : Phys) : Stress :=
  fun i j => (if i = j then 1 else 0) / radius r z - z i * z j / (radius r z) ^ 3

/-- The positive density weight `−(1/4) Δ²φ` in the core. -/
def densityWeight (r : ℝ) (z : Phys) : ℝ := (15 / 4) * r ^ 4 / (radius r z) ^ 7

/-- Stress contraction with the radial Hessian. -/
def stressWeight (S : Stress) (r : ℝ) (z : Phys) : ℝ :=
  ∑ i, ∑ j, S i j * hessian r z i j

/-- The signed radial estimate, in physical coordinates. -/
structure RadialEstimate (ρ : Phys → ℝ) (S : Phys → Stress) (R C : ℝ) : Prop where
  radius_pos : 0 < R
  density_locallyIntegrable : LocallyIntegrable ρ volume
  stress_locallyIntegrable : ∀ i j, LocallyIntegrable (fun x => S x i j) volume
  density_nonneg : ∀ᵐ x ∂(volume : Measure Phys), 0 ≤ ρ x
  stress_psd : ∀ᵐ x ∂(volume : Measure Phys), (S x).PosSemidef
  bound : ∀ x₀ : Phys, ∀ r : ℝ, 0 < r → r < R / 4 →
    (∫ x in Metric.ball x₀ R, stressWeight (S x) r (x - x₀)) +
      (∫ x in Metric.ball x₀ R, ρ x * densityWeight r (x - x₀)) ≤ C

variable {ρ : Phys → ℝ} {S : Phys → Stress} {R C : ℝ}

end WardMass

open WardMass

end ThermalCrystals
