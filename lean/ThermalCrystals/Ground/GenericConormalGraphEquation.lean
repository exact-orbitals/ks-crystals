import ThermalCrystals.Ground.GenericConormalGraphSources
import ThermalCrystals.Ground.GenericConormalComplexTests

/-! # The higher conormal equation in the original energy graph -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground.ColumnEngine
variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
local notation "μ" => (volume : Measure Phys)
local notation "W" => ProductChartGraph 3 Q H

omit [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
/-- The closure defining the physical test space is already determined by the two
real components of every scalar test and arbitrary complex spectator probes. -/
theorem chart_action_eq_of_real_tensors (E : Q →L[ℂ] H) {U : Set Phys} {D : Q → Prop} (L R : W →L⋆[ℂ] ℂ)
    (eq : ∀ (φ : Phys → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ), tsupport φ⊆U →
      ∀ a, D a → L (realChartTensor E hs hc a)=R (realChartTensor E hs hc a)) :
    ∀ w∈productChartCore E U D, L w=R w := by
  have contain : productChartCore E U D ≤ (L-R).ker := by
    apply Submodule.topologicalClosure_minimal _ _ (L-R).isClosed_ker
    apply Submodule.span_le.mpr
    rintro w ⟨φ,hs,hc,hu,a,ha,v,d⟩
    let p := productChartTensor E hs hc a
    have graph : w=p := by
      have spec := productChartTensor_spec E hs hc a
      exact Prod.ext (Lp.ext (v.trans spec.1.symm)) (funext fun j => Lp.ext ((d j).trans (spec.2 j).symm))
    change L w-R w=0
    rw [graph,complex_product_action_of_real E L R eq φ hs hc hu a ha,sub_self]
  exact fun w hw => sub_eq_zero.mp (contain hw)

namespace ConormalChartColumns
variable {E : Q →L[ℂ] H} {N : ℕ} (C : ConormalChartColumns E N) {U : Set Phys}
variable (F : ConormalChartForm Q U) (Z : ℝ)

end ConormalChartColumns
end ThermalCrystals.Ground.ColumnEngine
