module

public import Common.WeakGradient

/-!
# The Sobolev space `H¹(ℝ³)` of real functions

A function is in `H¹(ℝ³)` when it is in `L²` and has a weak gradient in `L²`. -/

@[expose] public section

open MeasureTheory

namespace RealAnalysis.H1

open RealAnalysis.WeakGradient

/-- `g` is an `L²` weak gradient of the `H¹` function `f`; it is
unique almost everywhere. -/
def IsH1Gradient (f : R3 → ℝ) (g : R3 → R3) : Prop :=
  MemLp f 2 vol3 ∧ MemLp g 2 vol3 ∧ HasWeakGradient f g

end RealAnalysis.H1
