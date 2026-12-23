module

public import ThermalCrystals.CutoffCalculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The damping weight of a configuration -/

open Filter Function InnerProductSpace Set
open scoped ContDiff InnerProductSpace Laplacian

@[expose] public noncomputable section
namespace ThermalCrystals

/-- The weight `exp(-ε Σ_i h(X_i)⁴)` of the configuration `X`. -/
def spectatorWeight {ι : Type*} [Fintype ι] (ε : ℝ) (h : Phys → ℝ) (X : ι → Phys) : ℝ :=
  Real.exp (-ε * (∑ i, h (X i) ^ 4))

end ThermalCrystals
