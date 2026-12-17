import Common.C2WeakGradient

/-!
# H¹(ℝ³) on the verified weak-gradient core

This is the one canonical definition of `H¹(ℝ³)` for real functions in this project. It is
built on the weak-gradient predicate `RealAnalysis.C2WeakGradient.HasWeakGradient` of
`Common/C2WeakGradient.lean`.

Only the definition is added here. No H¹ result beyond that core (density of test functions,
completeness, product or chain rules, Sobolev embeddings) is claimed.
-/

open MeasureTheory

namespace RealAnalysis.H1

open RealAnalysis.C2WeakGradient

/-- `f ∈ H¹(ℝ³)`: `f ∈ L²` and `f` has a weak gradient in `L²`. -/
def MemH1 (f : R3 → ℝ) : Prop :=
  MemLp f 2 vol3 ∧ ∃ g : R3 → R3, MemLp g 2 vol3 ∧ HasWeakGradient f g

/-- `g` is an `L²` weak gradient of the `H¹` function `f`. By
`HasWeakGradient.unique_l2` it is unique almost everywhere. -/
def IsH1Gradient (f : R3 → ℝ) (g : R3 → R3) : Prop :=
  MemLp f 2 vol3 ∧ MemLp g 2 vol3 ∧ HasWeakGradient f g

theorem memH1_iff (f : R3 → ℝ) : MemH1 f ↔ ∃ g, IsH1Gradient f g := by
  constructor
  · rintro ⟨hf, g, hg, hw⟩
    exact ⟨g, hf, hg, hw⟩
  · rintro ⟨g, hf, hg, hw⟩
    exact ⟨hf, g, hg, hw⟩

end RealAnalysis.H1
