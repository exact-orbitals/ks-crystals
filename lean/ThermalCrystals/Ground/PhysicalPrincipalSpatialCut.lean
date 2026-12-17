import ThermalCrystals.Ground.LiftPrincipalSecondTag
import ThermalCrystals.Ground.PhysicalVaryingTagCutIMS

/-! # The second-tag drift through a spatial and spectator cutoff -/

noncomputable section
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace BoundedContinuousFunction
attribute [local irreducible] ThermalCrystals.Ground.LiftRegularity.energyGraph
set_option maxHeartbeats 1200000
namespace ThermalCrystals.Ground.LiftRegularity

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

open private principal_mask base_drift_norm from ThermalCrystals.Ground.LiftPrincipalSecondTag

private theorem cut_drift (χ : Cutoff 3) (ζ : ℝ) (j : Fin 3) (v : Column 3 H) :
    tagCutMap χ (secondTagDriftMap ζ j [] v) = secondTagDriftMap ζ j [] (tagCutMap χ v) := by
  apply Lp.ext
  filter_upwards [cutColumn_ae χ (secondTagDriftMap ζ j [] v), secondTagDriftMap_ae ζ j [] v,
    secondTagDriftMap_ae ζ j [] (tagCutMap χ v), cutColumn_ae χ v] with y a b c d
  change cutColumn χ (secondTagDriftMap ζ j [] v) y = _
  rw [a,b,c,tagCutMap_apply,d,smul_comm]

end ThermalCrystals.Ground.LiftRegularity
