import ThermalCrystals.Ground.TwoHoleTailPhysicalLiteralTail

/-! A slice-axis weak derivative passes through a fixed column operator
to the first weak test of the angular tail. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

open private tail_test_map from ThermalCrystals.Ground.TwoHoleTailPhysicalTailDerivative

local notation "μ" => (volume : Measure Phys)

theorem physical_tail_first {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (T : K →L[ℂ] K) (R r : ℝ) {j : Fin 3}
    {u v : Lp (Lp K 2 μ) 2 μ} (weak : HasSliceAxisDerivative j u v) :
    PhysicalTailDerivative T R r j u v := by
  unfold HasSliceAxisDerivative at weak
  unfold PhysicalTailDerivative
  filter_upwards [weak] with x hx _ φ sm cp _
  let e : Phys := EuclideanSpace.single j 1
  have hf : Continuous (fun y => fderiv ℝ φ y e) :=
    (sm.continuous_fderiv (by simp)).clm_apply continuous_const
  rw [tail_test_map T (u x) hf (cp.fderiv_apply ℝ e), tail_test_map T (v x) sm.continuous cp]
  exact (congrArg T (hx φ sm cp)).trans (map_neg T _)

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain
