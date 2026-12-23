module

public import ThermalCrystals.Ground.AxisBootstrapSource
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # Reconstruction by one fixed finite Taylor polynomial -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter Function
open scoped Topology ContDiff
namespace ThermalCrystals.Ground.AxisBootstrap

/-- The Taylor polynomial through degree m, with factorial-normalized multilinear coefficients. -/
def polynomial {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : FormalMultilinearSeries ℝ (Chart d) E) (m : ℕ) (w : Chart d) :=
  ∑ k ∈ Finset.range (m+1), (k.factorial:ℝ)⁻¹ • P k (fun _ => w)

end ThermalCrystals.Ground.AxisBootstrap
