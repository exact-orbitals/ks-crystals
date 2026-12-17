import ThermalCrystals.Ground.MixedJetWord
import ThermalCrystals.Ground.TwoHoleLeafStatements
import ThermalCrystals.Ground.LiftDriftDerivatives

/-! # Ordinary forcing at the top X word and receiver order zero -/

noncomputable section

open MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

universe u

namespace ThermalCrystals.Ground

private theorem radial_slot_bound {m : ℕ} (κ : ℝ) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin m)) : ‖liftDriftComponent κ i x‖ ≤ |κ| := by
  rw [liftDriftComponent, norm_mul, Real.norm_eq_abs κ]
  apply mul_le_of_le_one_right (abs_nonneg _)
  rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  by_cases h : x = 0
  · simp [h]
  rw [← div_eq_inv_mul, div_le_one (norm_pos_iff.mpr h)]
  exact PiLp.norm_apply_le x i

private theorem radial_slot_mem {m : ℕ} {T K : Type*} [MeasurableSpace T] {μ : Measure T}
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    {x : T → EuclideanSpace ℝ (Fin m)} (hx : Measurable x)
    {v : T → K} (hv : MemLp v 2 μ) (κ : ℝ) (i : Fin m) :
    MemLp (fun z => liftDriftComponent κ i (x z) • v z) 2 μ := by
  have hm : Measurable (liftDriftComponent κ i ∘ x) :=
    (measurable_const.mul (measurable_norm.inv.mul (EuclideanSpace.proj i).continuous.measurable)).comp hx
  exact (lsmul ℝ ℝ : ℝ →L[ℝ] K →L[ℝ] K).memLp_of_bilin 2
    (memLp_top_of_bound hm.aestronglyMeasurable |κ| (.of_forall fun z => radial_slot_bound κ i (x z))) hv

end ThermalCrystals.Ground
