module

public import ThermalCrystals.Ground.AngularCuspEquation
public import ThermalCrystals.Ground.LiftTensorEnergyEquation
public import ThermalCrystals.Ground.LiftRadialEnergyTests
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.Algebra.Star.Unitary
public import ThermalCrystals.Ground.LiftModeEquation

/-! # Test the signed first-order source of the radial x gauge -/

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric ContinuousLinearMap
open scoped Topology InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnRegularity

variable {n : ℕ} {F H E : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [CompleteSpace H] in
theorem test_smul_int {f : Euclid n → H} (mf : MemLp f 2 volume) {φ : Euclid n → ℝ}
    (s : Continuous φ) (c : HasCompactSupport φ) : Integrable (fun x => φ x • f x) :=
  (mf.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport s c

end ThermalCrystals.Ground.LiftRegularity
