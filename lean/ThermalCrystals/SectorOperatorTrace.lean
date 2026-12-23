module

public import ThermalCrystals.PeriodicGreenSymbol
public import ThermalCrystals.SectorKinetic
public import ThermalCrystals.CanonicalGibbsWeights
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-! # Positive trace class operators on the antisymmetric sector -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Finset InnerProductSpace
open scoped ENNReal InnerProductSpace
namespace ThermalCrystals.Interacting
/-- The operator `T` is compact and positive, its range is in the antisymmetric sector, and its
trace in every Hilbert basis is `mass`. -/
structure GibbsCell.SectorOperatorTrace {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    {l : ℕ} {hl : 1≤l} (B : GibbsCell M β l hl)
    (T : SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3) →L[ℂ] SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3))
    (mass : ℝ) : Prop where
  compact : IsCompactOperator T
  positive : T.IsPositive
  sector : ∀ z, T z ∈ B.trace.space (Λ.supercell l hl)
  trace : ∀ {ι : Type} [Countable ι] (e : HilbertBasis ι ℂ (SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3))),
    HasSum (fun i => (inner ℂ (e i) (T (e i))).re) mass

end ThermalCrystals.Interacting
