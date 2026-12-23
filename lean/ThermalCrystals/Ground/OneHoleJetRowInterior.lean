module

public import ThermalCrystals.Ground.OneTagRowExists
public import ThermalCrystals.Ground.OneHoleJetTop

/-! # Restricting chart forms

A chart form of order `k` on an open set restricts to any smaller set and any lower order
(`restrictOrder`). The realization carrier of a norming form realization in a
separable space is separable (`NormingFormRealization.separableSpace_carrier`).
-/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff
namespace ThermalCrystals.Ground

namespace ColumnRegularity.AngularChartDomain.Mask.ChartForm

variable {F Q H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {n k m : ℕ} {G : AngularChartDomain F Q H n} {J : G.Mask} {U : Set Phys} {σ C₁ C₂ : ℝ}

/-- Restrict a chart form to a smaller set and a lower order (`ChartForm.restrict` keeps the order).
-/
def restrictOrder (A : J.ChartForm U k m σ C₁ C₂) {O : Set Phys} (hO : O ⊆ U) {j : ℕ} (hj : j ≤ k) :
    J.ChartForm O j m σ C₁ C₂ where
  held := A.held
  spec := A.spec
  pair := A.pair
  spec_smooth f h := ((A.spec_smooth f h).of_le (by exact_mod_cast hj)).mono hO
  pair_smooth f h := ((A.pair_smooth f h).of_le (by exact_mod_cast hj)).mono hO
  spec_bound i hi x hx f h := A.spec_bound i (hi.trans hj) x (hO hx) f h
  pair_bound i hi x hx f h := A.pair_bound i (hi.trans hj) x (hO hx) f h
  multiply x hx f h := A.multiply x (hO hx) f h
  derivative := A.derivative
  ims x hx f := A.ims x (hO hx) f
  coercive x hx f := A.coercive x (hO hx) f

end ColumnRegularity.AngularChartDomain.Mask.ChartForm

/-- The carrier of a norming form realization in a separable space is separable. -/
instance NormingFormRealization.separableSpace_carrier {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [TopologicalSpace.SeparableSpace K] {domain : Set K}
    {pair : K → K → ℂ} (Q : NormingFormRealization K domain pair) :
    TopologicalSpace.SeparableSpace Q.Carrier :=
  ColumnRegularity.TransverseDomain.separable_of_embedding Q.evaluation Q.evaluation_injective

end ThermalCrystals.Ground
