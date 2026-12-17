import ThermalCrystals.Ground.PhysicalConormalCommonCore

/-! # The scalar kinetic and pole terms on one localized Cartesian energy state -/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal
open private weakGradient_comp from ThermalCrystals.Ground.GenericConormalTagFormEquation
local notation "μ" => (volume : Measure Phys)
variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem integral_inner_test (v : H) (u : Column 3 H) {ψ : Phys→ℝ}
    (s : Continuous ψ) (c : HasCompactSupport ψ) :
    (∫ x, ψ x • inner ℂ v (u x)).re=inner ℝ (∫ x, ψ x • u x) v := by
  have integ := ((Lp.memLp u).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport s c
  rw [real_inner_comm,real_inner_eq_re_inner (𝕜:=ℂ),←integral_inner (𝕜:=ℂ) integ v]
  apply congrArg Complex.re
  exact integral_congr_ae (.of_forall fun x => ((innerSL ℂ v).map_smul_of_tower (ψ x) (u x)).symm)

end ThermalCrystals.Ground.LiftRegularity
