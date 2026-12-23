module

public import ThermalCrystals.Ground.AngularSupportedFibre
public import ThermalCrystals.Ground.ProductChartMultiplier

/-! # The physical transverse cutoff and spectator action on the common weak graph -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace
namespace ThermalCrystals.Ground.ColumnRegularity.TransverseDomain

local notation "volY" => (volume : Measure Phys)

section Multiplier
variable {B D : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup D] [NormedSpace ℂ D]

/-- The same bounded real cutoff multiplies an operator acting only on spectators. -/
def observe (T : B →L[ℂ] D) (f : Phys → ℝ) (mf : MemLp f ∞ volY) :
    Lp B 2 volY →L[ℂ] Lp D 2 volY :=
  (scalarMul (Complex.ofRealCLM ∘ f) (Complex.ofRealCLM.comp_memLp' mf)).comp (T.compLpL 2 volY)

/-- The induced spectator operator is represented almost everywhere by the bounded pointwise
multiplier. -/
theorem observe_ae (T : B →L[ℂ] D) (f : Phys → ℝ) (mf : MemLp f ∞ volY) (u : Lp B 2 volY) :
    ⇑(observe T f mf u) =ᵐ[volY] fun y => f y • T (u y) := by
  filter_upwards [scalarMul_ae _ (Complex.ofRealCLM.comp_memLp' mf) (T.compLp u),T.coeFn_compLp u] with y hy he
  exact hy.trans (by rw [he]; exact Complex.coe_smul ..)

end Multiplier

end ThermalCrystals.Ground.ColumnRegularity.TransverseDomain
