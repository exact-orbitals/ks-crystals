import ThermalCrystals.Ground.OneHoleJetLiftLocalFormDifference
import ThermalCrystals.Ground.OneHoleJetLiftDoubleProduct
import ThermalCrystals.Ground.OneHoleJetLiftTagSecond

/-! # Recovering the physical Hessian from the signed differences

Only the pole and the cutoff error are transferred to the test.
The differentiated regular source stays in the signed pairing.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnEngine
open private cut_mask_pair from ThermalCrystals.Ground.OneHoleJetLiftIMS
open private pole_cost from ThermalCrystals.Ground.OneHoleJetLiftTag
open private recover_physical from ThermalCrystals.Ground.LiftWeightedSuccessor

section RealColumns
variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

end RealColumns

attribute [local instance] InnerProductSpace.complexToReal

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]

private theorem form_transverse_le (I : F →L[ℝ] H) (v : energyGraph 3 I) :
    ‖energyTransverse I v‖ ≤ ‖v‖ := by
  simpa only [one_mul] using ((energyTransverse I).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (energyTransverse_norm_le I) (norm_nonneg v))

private theorem form_gradient_le (I : F →L[ℝ] H) (v : energyGraph 3 I) (j : Fin 3) :
    ‖energyGradient I j v‖ ≤ 2*‖v‖ := by
  have h : Real.sqrt 2 ≤ 2 := by
    apply Real.sqrt_le_iff.mpr
    norm_num
  exact ((energyGradient I j).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right ((energyGradient_norm_le I j).trans h) (norm_nonneg v))

end ThermalCrystals.Ground.LiftRegularity
