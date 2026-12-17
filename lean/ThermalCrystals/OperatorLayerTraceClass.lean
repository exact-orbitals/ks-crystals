import ThermalCrystals.OperatorLayerNormality

open MeasureTheory Filter Set Topology Complex InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace
noncomputable section
namespace ThermalCrystals.OperatorLayerTraceClass
open DensityMatrix
local notation "H" => Lp ℂ 2 μcell
local notation "BOp" => H →L[ℂ] H
local instance traceClassOperatorNormedGroup : NormedAddCommGroup BOp := ContinuousLinearMap.toNormedAddCommGroup
local instance traceClassOperatorNormedSpace : NormedSpace ℂ BOp := ContinuousLinearMap.toNormedSpace

/-- Trace-class normal pairings, realized as the norm closure of the complex span of
rank-one vector functionals in the dual of bounded operators. The inherited norm is
the variational trace norm; singular dual functionals are not added by completion. -/
def traceClassSpace : Submodule ℂ (StrongDual ℂ BOp) :=
  (Submodule.span ℂ (Set.range (vectorFunctional : H → StrongDual ℂ BOp))).topologicalClosure

lemma traceClassSpace_closed : IsClosed (traceClassSpace : Set (StrongDual ℂ BOp)) :=
  Submodule.isClosed_topologicalClosure _

lemma vectorFunctional_mem_traceClass (u : H) : vectorFunctional u ∈ traceClassSpace :=
  (Submodule.le_topologicalClosure _) (Submodule.subset_span (Set.mem_range_self u))

/-- Every positive spectral density matrix gives an actual member of the trace-class
realization, by its absolutely convergent nuclear series. -/
theorem traceFunctional_mem_traceClass (γ : DensityMatrix) : γ.traceFunctional ∈ traceClassSpace := by
  apply traceClassSpace_closed.mem_of_tendsto γ.functional_summable.hasSum.tendsto_sum_nat
  apply Eventually.of_forall
  intro N
  exact traceClassSpace.sum_mem (fun i _ => traceClassSpace.smul_mem _ (vectorFunctional_mem_traceClass (γ.vector i)))

end ThermalCrystals.OperatorLayerTraceClass
