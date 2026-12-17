import ThermalCrystals.Ground.OneHoleJetTailSetup
import ThermalCrystals.Ground.TwoHoleTailStepCosts

/-! # The base payment of the root word

The base slot of the root column is paid by its plain `L²` mass: the radial cutoff and
the mask are contractions, and the degree-0 tail is the column itself.

-/

noncomputable section
open MeasureTheory Set Metric
namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The degree-0 tail is the identity. -/
@[simp] theorem angularTail_zero_apply (v : Lp H 2 μ) : angularTail 0 v = v := by
  simp [angularTail]

end ThermalCrystals.Ground.ColumnEngine

namespace ThermalCrystals.Ground

open ColumnEngine

local notation "μ" => (volume : Measure Phys)

/-- The squared `L²` norm is the integral of the squared pointwise norm. -/
theorem integral_norm_sq_eq_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (p : Lp H 2 μ) : (∫ x, ‖p x‖ ^ 2) = ‖p‖ ^ 2 := by
  calc
    _ = ∫ x, (inner ℂ (p x) (p x)).re :=
      integral_congr_ae (.of_forall fun x => (inner_self_eq_norm_sq (𝕜 := ℂ) (p x)).symm)
    _ = (inner ℂ p p).re := by
      rw [L2.inner_def]
      exact integral_re (L2.integrable_inner (𝕜 := ℂ) p p)
    _ = _ := inner_self_eq_norm_sq (𝕜 := ℂ) p

end ThermalCrystals.Ground
