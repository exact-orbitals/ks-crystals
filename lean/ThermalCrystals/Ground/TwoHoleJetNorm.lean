module

public import ThermalCrystals.Ground.SobolevTraceMixed
public import ThermalCrystals.Ground.SobolevJetRepresentative
public import ThermalCrystals.Ground.RadialHardy
public import ThermalCrystals.Ground.LocalSobolevJet
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import ThermalCrystals.Ground.SphericalHarmonicComplete
public import ThermalCrystals.Ground.PartialWaveLift

/-! Squared Sobolev norms of ordered Cartesian jets on an open set. -/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter
open scoped ContDiff ENNReal Topology

universe u

namespace ThermalCrystals.Ground

/-- Ordered squared `L^2` seminorm on a domain `U` in `R^n` at derivative order `k` above `w`. -/
def localJetIntegral {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    (U : Set (EuclideanSpace ℝ (Fin n)))
    (J : List (Fin n) → EuclideanSpace ℝ (Fin n) → H) :
    ℕ → List (Fin n) → ℝ
  | 0, w => ∫ x in U, ‖J w x‖ ^ 2 ∂(volume : Measure (EuclideanSpace ℝ (Fin n)))
  | k + 1, w => ∑ j : Fin n, localJetIntegral U J k (j :: w)

/-- Full squared `H^p(U; H)` norm of an ordered Cartesian jet on `U`. -/
def localJetNormSq {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    (U : Set (EuclideanSpace ℝ (Fin n)))
    (J : List (Fin n) → EuclideanSpace ℝ (Fin n) → H) (p : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (p + 1), localJetIntegral U J k []

theorem localJetIntegral_nonneg {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    (U : Set (EuclideanSpace ℝ (Fin n))) (J : List (Fin n) → EuclideanSpace ℝ (Fin n) → H) :
    ∀ k w, 0 ≤ localJetIntegral U J k w
  | 0, _ => integral_nonneg fun _ => sq_nonneg _
  | k + 1, w => Finset.sum_nonneg fun j _ => localJetIntegral_nonneg U J k (j :: w)

theorem localJetNormSq_nonneg {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    (U : Set (EuclideanSpace ℝ (Fin n))) (J : List (Fin n) → EuclideanSpace ℝ (Fin n) → H)
    (p : ℕ) : 0 ≤ localJetNormSq U J p :=
  Finset.sum_nonneg fun _ _ => localJetIntegral_nonneg U J _ _

end ThermalCrystals.Ground
