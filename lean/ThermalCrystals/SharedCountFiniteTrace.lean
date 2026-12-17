import ThermalCrystals.PhysicalBoundary
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-! # Finite placement sums in the prescribed canonical sector

The trace specification is the one from `LocalGibbsWindowMixture`.
A fixed finite crystal has finitely many placements; finite sums preserve
the trace even while some chambers have zero mass.
-/
noncomputable section
open MeasureTheory Set Filter Topology Finset InnerProductSpace
open scoped ENNReal InnerProductSpace
namespace ThermalCrystals.PhysicalBoundary
/-- The unnormalized operator retains its compactness, physical range and
basis-independent Hilbert-space trace, including at zero accepted mass. -/
structure GibbsCell.SectorOperatorTrace {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    {l : ℕ} {hl : 1≤l} (B : GibbsCell M β l hl)
    (T : SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3) →L[ℂ] SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3))
    (mass : ℝ) : Prop where
  compact : IsCompactOperator T
  positive : T.IsPositive
  sector : ∀ z, T z ∈ B.trace.space (Λ.supercell l hl)
  trace : ∀ {ι : Type} [Countable ι] (e : HilbertBasis ι ℂ (SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3))),
    HasSum (fun i => (inner ℂ (e i) (T (e i))).re) mass

end ThermalCrystals.PhysicalBoundary
