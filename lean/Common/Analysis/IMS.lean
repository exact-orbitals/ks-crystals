import Common.Analysis.ProbeFree

/-! # Shared analysis lemmas: IMS

Declarations used by more than one library. Their names keep the namespace in which
they were first stated. -/

open MeasureTheory Filter Set Topology
open scoped ContDiff ENNReal InnerProductSpace

noncomputable section

namespace CoulombSystems

open RealAnalysis.C2WeakGradient RealAnalysis.H1

/-- The classical gradient obeys the product rule for smooth real functions. -/
theorem gradient_mul {η ζ : R3 → ℝ} (hη : ContDiff ℝ ∞ η) (hζ : ContDiff ℝ ∞ ζ) (x : R3) :
    gradient (fun x => η x * ζ x) x = η x • gradient ζ x + ζ x • gradient η x := by
  simp [gradient, fderiv_fun_mul (hη.differentiable (by simp) x)
    (hζ.differentiable (by simp) x)]

end CoulombSystems
