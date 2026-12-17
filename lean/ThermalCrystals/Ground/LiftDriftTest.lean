import ThermalCrystals.Ground.LiftPhysicalDriftSource

/-! # The bounded ambient drift multiplier -/

noncomputable section
open MeasureTheory Filter ContinuousLinearMap
open scoped ENNReal
namespace ThermalCrystals.Ground.LiftRegularity

variable {m : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem driftComponent_le (κ : ℝ) (k : Fin m) (x : Space m) :
    ‖liftDriftComponent κ k x‖ ≤ |κ| := by
  rw [liftDriftComponent,norm_mul,Real.norm_eq_abs κ]
  apply mul_le_of_le_one_right (abs_nonneg _)
  rw [norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  by_cases h : x=0
  · simp [h]
  rw [←div_eq_inv_mul,div_le_one (norm_pos_iff.mpr h)]
  exact PiLp.norm_apply_le x k

/-- The true X-drift coefficient on the ambient test, including its sign. -/
def xDriftTest (κ : ℝ) (k : Fin m) (v : Column m H) : Column m H :=
  jetColumn (fun x => liftDriftComponent κ k x • v x)

theorem xDriftTest_ae (κ : ℝ) (k : Fin m) (v : Column m H) :
    ⇑(xDriftTest κ k v) =ᵐ[volume] fun x => liftDriftComponent κ k x • v x := by
  apply jetColumn_ae
  have hm : Measurable (liftDriftComponent κ k) := measurable_const.mul (measurable_norm.inv.mul (EuclideanSpace.proj k).continuous.measurable)
  exact (lsmul ℝ ℝ : ℝ →L[ℝ] H →L[ℝ] H).memLp_of_bilin 2
    (memLp_top_of_bound hm.aestronglyMeasurable |κ| (Eventually.of_forall (driftComponent_le κ k))) (Lp.memLp v)

end ThermalCrystals.Ground.LiftRegularity
