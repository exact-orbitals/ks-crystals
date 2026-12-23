module

public import ThermalCrystals.Ground.OneHoleJetTailLocalization
public import ThermalCrystals.Ground.TwoHoleTailStepCosts

/-! The empty conormal derivative has its squared norm bounded by the plain L² mass of the masked
and radially cut column. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
namespace ThermalCrystals.Ground.ColumnRegularity

local notation "μ" => (volume : Measure Phys)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

end ThermalCrystals.Ground.ColumnRegularity

namespace ThermalCrystals.Ground

open ColumnRegularity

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
