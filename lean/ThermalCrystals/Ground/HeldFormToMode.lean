module

public import ThermalCrystals.Ground.ProductEnergyTest
public import ThermalCrystals.Ground.NormingExteriorForm
public import ThermalCrystals.Ground.TwoHoleFormChart
public import ThermalCrystals.Ground.TwoHoleMultiplierJets
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import ThermalCrystals.Ground.NormingFormMultiplier
public import ThermalCrystals.Ground.LiftSecondTagForm
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.Topology.UniformSpace.Equiv
public import ThermalCrystals.Ground.AngularPrimaryKinetic

/-! Product testing of the graph of the held form in the mode equation. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace ENNReal
namespace ThermalCrystals.Ground
open LiftRegularity GroundCell
attribute [local instance] InnerProductSpace.complexToReal

theorem same_real_inner {E : Type*} [SeminormedAddCommGroup E]
    (a b : InnerProductSpace ℝ E) (x y : E) :
    @inner ℝ E a.toInner x y = @inner ℝ E b.toInner x y :=
  (@real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two E _ a x y).trans
    (@real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two E _ b x y).symm

end ThermalCrystals.Ground
