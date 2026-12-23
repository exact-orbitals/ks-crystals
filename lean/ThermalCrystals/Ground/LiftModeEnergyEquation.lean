module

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

/-! # The mixed-energy equation for one projected harmonic -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.LiftRegularity

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
local instance mixedRealInner : InnerProductSpace ℝ H := InnerProductSpace.complexToReal

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem kinetic_eq {n : ℕ} (φ : Euclid n → ℝ) (s : ContDiff ℝ ∞ φ) (c : HasCompactSupport φ)
    (g : Fin n → Column n H) (v : H) :
    inner ℝ (modeKinetic φ (fun i => g i)) v = ∑ i, inner ℝ
      (∫ x, fderiv ℝ φ x (EuclideanSpace.single i (1:ℝ)) • g i x) v := by
  let p := fun (i : Fin n) x => fderiv ℝ φ x (EuclideanSpace.single i (1:ℝ))
  have mc (i : Fin n) : MemLp (p i) 2 volume :=
    ((s.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport (c.fderiv_apply ℝ _)
  have mi (i : Fin n) : Integrable (fun x => p i x • g i x) :=
    memLp_one_iff_integrable.mp ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] H →L[ℝ] H).memLp_of_bilin 1 (mc i) (Lp.memLp (g i)))
  change inner ℝ (∫ x, ∑ i, p i x • g i x) v=_
  rw [integral_finsetSum _ (fun i _ => mi i),sum_inner]

end ThermalCrystals.Ground.LiftRegularity
