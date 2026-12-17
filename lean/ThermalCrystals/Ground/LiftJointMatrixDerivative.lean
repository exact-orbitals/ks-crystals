import ThermalCrystals.Ground.LiftWeakMatrixDerivative
import ThermalCrystals.Ground.LiftWeightedIMS

/-! # The second-tag weak matrix law for joint lifted and spectator tests -/

noncomputable section
open MeasureTheory ContinuousLinearMap Set
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private def columnMatrix (n : ℕ) : (F →L[ℝ] F) →L[ℝ] (Column n F →L[ℝ] Column n F) :=
  (ContinuousLinearMap.id ℝ (F →L[ℝ] F)).compLpL₂ 2 volume

private theorem map_line {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (M : E →L[ℝ] V) {f : Space 3 → E} {d : E} {y e : Space 3}
    (h : HasLineDerivAt ℝ f d y e) : HasLineDerivAt ℝ (fun y => M (f y)) (M d) y e := by
  change HasDerivAt (fun t : ℝ => f (y+t•e)) d 0 at h
  exact (M.hasFDerivAt (x:=f (y+(0:ℝ)•e))).comp_hasDerivAt 0 h

end ThermalCrystals.Ground.LiftRegularity
