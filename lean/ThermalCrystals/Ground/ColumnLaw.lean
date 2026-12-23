module

public import ThermalCrystals.Ground.ColumnTransport

/-!
# The configuration law of a column

Measurability and total mass of `columnLaw`, and integrals against it.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff InnerProductSpace

namespace ThermalCrystals.Ground

open Interacting Spectator SmoothMultiplier

namespace Transport

section Expectation

variable {n : ℕ}

theorem measurable_columnDensity (S : Lattice) (v : ColumnSpace S n) :
    Measurable fun p => ‖v p‖ₑ ^ 2 :=
  (Lp.stronglyMeasurable v).measurable.eNorm.pow_const 2

/-- The squared norm of a column is the total mass of `|v|²`. -/
theorem lintegral_column_norm_sq (S : Lattice) (v : ColumnSpace S n) :
    ∫⁻ p, ‖v p‖ₑ ^ 2 ∂columnMeasure S n = ENNReal.ofReal (‖v‖ ^ 2) := by
  have hnorm : ‖v‖ ^ 2 = ∫ p, ‖v p‖ ^ 2 ∂columnMeasure S n := by
    have h := norm_sq_toLp (Lp.memLp v)
    rwa [Lp.toLp_coeFn] at h
  rw [hnorm, ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq_Lp v)
    (ae_of_all _ fun _ => sq_nonneg _)]
  refine lintegral_congr fun p => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- Integrals against the density measure `|v|² d(columnMeasure)`. -/
theorem integral_withDensity_column (S : Lattice) (v : ColumnSpace S n)
    (g : ColumnIndex n → ℝ) :
    ∫ p, g p ∂(columnMeasure S n).withDensity (fun p => ‖v p‖ₑ ^ 2) =
      ∫ p, g p * ‖v p‖ ^ 2 ∂columnMeasure S n := by
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_columnDensity S v)
    (ae_of_all _ fun p => ENNReal.pow_lt_top eNorm_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [ENNReal.toReal_pow, toReal_eNorm, smul_eq_mul]
  ring

end Expectation

section TagCore

variable {n : ℕ}

/-- The total mass of `columnLaw` is `‖v‖²`. -/
theorem columnLaw_univ (S : Lattice) (v : ColumnSpace S n) :
    columnLaw S v univ = ENNReal.ofReal (‖v‖ ^ 2) := by
  unfold columnLaw
  rw [Measure.map_apply (f := fun p : ColumnIndex n => p.2.2)
      (measurable_snd.comp measurable_snd) MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_column_norm_sq]

end TagCore

end Transport

end ThermalCrystals.Ground
