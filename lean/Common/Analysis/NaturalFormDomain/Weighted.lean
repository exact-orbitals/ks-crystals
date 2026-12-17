import Common.Analysis.BoundedCompact
import Common.Analysis.WeakGradConst

/-! # Shared analysis lemmas: NaturalFormDomain.Weighted

Declarations used by more than one library. Their names keep the namespace in which
they were first stated. -/

open MeasureTheory Filter Set Topology
open scoped ENNReal InnerProductSpace
noncomputable section
namespace CoulombSystems.NaturalFormDomain
open RealAnalysis.C2WeakGradient RealAnalysis.H1

/-- Multiplication by √|v| turns the absolute potential energy into a squared L² norm. -/
def weighted (v f : R3 → ℝ) : R3 → ℝ := fun x => Real.sqrt |v x| * f x

end CoulombSystems.NaturalFormDomain
