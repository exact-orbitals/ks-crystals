module

public import ThermalCrystals.Ground.TwoHoleShellRatesRadialCutoff
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic
public import ThermalCrystals.Ground.SobolevTraceRadial

/-! # Shell rates: base shell rates `3/2` of the Euler profiles of a radial `H^{d+3}` jet -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff ENNReal Topology

universe u

namespace ThermalCrystals.Ground.ShellRates

section Words
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H]

/-- The weighted derivative integral of a jet with an added first derivative is bounded by the
corresponding higher-order integral. -/
theorem hardyJetIntegral_cons_le (K : List (Fin n) → EuclideanSpace ℝ (Fin n) → H) (q : ℕ)
    (i : Fin n) (z : List (Fin n)) : hardyJetIntegral K q (i :: z) ≤ hardyJetIntegral K (q + 1) z :=
  Finset.single_le_sum (f := fun j => hardyJetIntegral K q (j :: z))
    (fun _ _ => hardyJetIntegral_nonneg _ _ _) (Finset.mem_univ i)

/-- The weighted derivative integral of an extended jet is bounded by the integral at the sum of
derivative orders. -/
theorem hardyJetIntegral_append_le (K : List (Fin n) → EuclideanSpace ℝ (Fin n) → H) :
    ∀ (v w : List (Fin n)) (q : ℕ),
      hardyJetIntegral K q (v ++ w) ≤ hardyJetIntegral K (q + v.length) w
  | [], w, q => by simp
  | i :: v, w, q => by
      refine (hardyJetIntegral_cons_le K q i (v ++ w)).trans ?_
      rw [List.length_cons, show q + (v.length + 1) = q + 1 + v.length by omega]
      exact hardyJetIntegral_append_le K v w (q + 1)

end Words

end ThermalCrystals.Ground.ShellRates
