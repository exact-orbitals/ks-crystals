module

public import ThermalCrystals.Ground.AngularRegularization

/-! # Global bounds for a fixed positive regularization of the angular weight -/

@[expose] public noncomputable section
open MeasureTheory
open scoped ContDiff ENNReal
namespace ThermalCrystals.Ground.ColumnRegularity

/-- At fixed positive regularization the radial weight is smooth through the origin. -/
theorem contDiff_angularWeight (a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ ∞ (fun x : Phys => angularWeight a δ ‖x‖) :=
  ((contDiff_norm_sq ℝ).add contDiff_const).rpow_const_of_ne fun x => by
    change ‖x‖^2+δ^2 ≠ 0
    positivity

/-- The positive regularization parameter controls the maximum of the radial weight. -/
theorem angularWeight_bounded {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) (r : ℝ) :
    angularWeight a δ r ≤ δ^(-a) := by
  calc angularWeight a δ r ≤ (δ^2)^(-a/2 : ℝ) := by
         apply Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [sq_nonneg r]) (by linarith)
       _ = _ := by rw [←Real.rpow_natCast, ←Real.rpow_mul hδ.le]; congr 1; push_cast; ring

/-- The regularized angular weight is essentially bounded. -/
theorem memLp_top_angularWeight {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) :
    MemLp (fun x : Phys => angularWeight a δ ‖x‖) ∞ (volume : Measure Phys) := by
  apply memLp_top_of_bound (contDiff_angularWeight a hδ).continuous.aestronglyMeasurable
    (δ^(-a)) (ae_of_all _ fun x => ?_)
  simpa only [Real.norm_eq_abs,abs_of_pos (angularWeight_pos a hδ _)] using angularWeight_bounded ha hδ ‖x‖

end ThermalCrystals.Ground.ColumnRegularity
