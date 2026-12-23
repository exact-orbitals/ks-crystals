module

public import ThermalCrystals.Ground.SurvivingTrace
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import ThermalCrystals.Ground.BoundedMultiplierVector
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import ThermalCrystals.Ground.TwoTagDisplacements
public import ThermalCrystals.Ground.TestedTwoTagLiftPolar
public import ThermalCrystals.Ground.PolarTestFunctions
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Group.MeasurableEquiv
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import ThermalCrystals.Ground.TwoHoleTailWeights
public import ThermalCrystals.Ground.NestedTwoTagMasks
public import ThermalCrystals.Ground.FirstTagSourcePair
public import ThermalCrystals.Ground.NormingTaylorKernel
public import ThermalCrystals.Ground.TwoHoleLiftBase
public import Mathlib.Data.Set.Finite.List
public import ThermalCrystals.Ground.OneHoleRegularity
public import ThermalCrystals.Ground.NuclearChartRegularity
public import ThermalCrystals.Ground.RetainedChartExists
public import ThermalCrystals.Ground.RetainedChartAbsurd

/-! # Decay of the contact at another nucleus -/

@[expose] public noncomputable section

open Filter Topology

namespace ThermalCrystals.Ground.AveragedRotation

open Interacting Transport

set_option maxHeartbeats 1500000 in
/-- At every nucleus other than the centre and every fixed mask width, the contact of the surviving
trace seen through the two-hole mask tends to zero. -/
theorem cutoffSecondElectronDensity_tendsto_zero
    {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : SurvivingTrace M c)
    (p : (_ : M.Site) × (Fin 3 → ℤ)) (hp : crystalNucleus M p ≠ c)
    {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun j =>
      cutoffSecondElectronDensity (Λ.supercell (T.G.size j) (T.G.size_pos j)) (T.hn j) T.hr c
        (crystalNucleus M p) ρ (T.G.size j)
        (oneHoleMaskedTrace (T.G.ensemble j) c (centreCharge M c) T.δ T.m (T.i j)))
      atTop (𝓝 0) := by
  by_contra hFailed
  let q := T.m - 1
  have hDegree : q + 1 = T.m := Nat.sub_add_cancel T.hm
  let a : ℕ → Fin (2 * (q + 1) + 1) := fun j =>
    Fin.cast (congrArg (fun d : ℕ => 2 * d + 1) hDegree.symm) (T.i j)
  have hCastTrace (d : ℕ) (hd : d = T.m) (j : ℕ) :
      oneHoleMaskedTrace (T.G.ensemble j) c (centreCharge M c) T.δ d
        (Fin.cast (congrArg (fun k : ℕ => 2 * k + 1) hd.symm) (T.i j)) =
      oneHoleMaskedTrace (T.G.ensemble j) c (centreCharge M c) T.δ T.m (T.i j) := by
    subst d
    rfl
  have hSame (j : ℕ) :
      oneHoleMaskedTrace (T.G.ensemble j) c (centreCharge M c) T.δ (q + 1) (a j) =
      oneHoleMaskedTrace (T.G.ensemble j) c (centreCharge M c) T.δ T.m (T.i j) :=
    hCastTrace (q + 1) hDegree j
  have hTwo (j : ℕ) : 2 ≤ M.q * (T.G.size j) ^ 3 := by
    have hSpectators : 1 ≤ spectators M (T.G.size j) :=
      (Nat.succ_le_succ (Nat.zero_le _)).trans_eq (T.hn j).symm
    have hCount : M.q * (T.G.size j) ^ 3 = spectators M (T.G.size j) + 1 :=
      particles_succ M (T.G.size_pos j)
    omega
  let U : RetainedSequence M c := {
    seq := T.G
    two := hTwo
    hn := T.hn
    q := q
    a := a
    ρ_c := T.ρc
    centre := T.centre
    δ := T.δ
    δ_pos := T.hδ
    lower := fun σ hσ d hd b => T.lower σ hσ d (hd.trans_eq hDegree) b
    rcut := T.r
    cut_pos := T.hr
    cut_chart := T.hrρ
    cut_hole := T.hrδ
    p := p
    ne_centre := hp
    ρ := ρ
    ρ_pos := hρ
    failed := fun h => hFailed (by simpa only [hSame] using h) }
  exact (U.exists_retainedChart).elim
    (RetainedSequence.retainedChart_absurd U)

end ThermalCrystals.Ground.AveragedRotation
