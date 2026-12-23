module

public import ThermalCrystals.Ground.ConormalNestedPlateau
public import ThermalCrystals.Ground.AngularGroundGraphTest
public import ThermalCrystals.Ground.MultiplierPeriodicSymbol
public import ThermalCrystals.Ground.ConormalScalarEquation
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import ThermalCrystals.Ground.HeldFormToMode
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.Algebra.Star.Unitary
public import ThermalCrystals.Ground.LiftedCuspSourceTest
public import ThermalCrystals.Ground.LiftColumnCut
public import ThermalCrystals.Ground.ConormalFlexibleCutoff

/-! The scalar kinetic and pole pairings of a localized Cartesian energy vector. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnRegularity
attribute [local instance] InnerProductSpace.complexToReal
variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem integral_inner_test (v : H) (u : Column 3 H) {ψ : Phys→ℝ}
    (s : Continuous ψ) (c : HasCompactSupport ψ) :
    (∫ x, ψ x • inner ℂ v (u x)).re=inner ℝ (∫ x, ψ x • u x) v := by
  have integ := ((Lp.memLp u).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport s c
  rw [real_inner_comm,real_inner_eq_re_inner (𝕜:=ℂ),←integral_inner (𝕜:=ℂ) integ v]
  apply congrArg Complex.re
  exact integral_congr_ae (.of_forall fun x => ((innerSL ℂ v).map_smul_of_tower (ψ x) (u x)).symm)

end ThermalCrystals.Ground.LiftRegularity
