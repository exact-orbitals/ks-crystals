module

public import ThermalCrystals.Ground.AngularJointKinetic
public import ThermalCrystals.Ground.AngularTestGradient

/-! # Two-tag tensor tests and their separate Cartesian derivatives -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.ColumnRegularity
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
local notation "P" => Phys × Phys
local notation "ν" => (volume : Measure P)

omit [CompleteSpace K] in
/-- The complex inner product of two joint L² fields is integrable. -/
theorem jointPair_integrable {v u : P → K} (mv : MemLp v 2 ν) (mu : MemLp u 2 ν) :
    Integrable (fun z => ⟪v z,u z⟫_ℂ) ν := by
  apply (L2.integrable_inner (𝕜:=ℂ) (mv.toLp v) (mu.toLp u)).congr
  filter_upwards [mv.coeFn_toLp,mu.coeFn_toLp] with z ev eu
  rw [ev,eu]

end ThermalCrystals.Ground.ColumnRegularity
