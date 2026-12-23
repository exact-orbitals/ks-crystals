module

public import Common.Analysis.ProbeFree

/-! # The gradient of a product of smooth functions -/

open MeasureTheory Filter Set Topology
open scoped ContDiff ENNReal InnerProductSpace

@[expose] public noncomputable section

namespace CoulombSystems

open RealAnalysis.WeakGradient RealAnalysis.H1

/-- The classical gradient obeys the product rule for smooth real functions. -/
theorem gradient_mul {η ζ : R3 → ℝ} (hη : ContDiff ℝ ∞ η) (hζ : ContDiff ℝ ∞ ζ) (x : R3) :
    gradient (fun x => η x * ζ x) x = η x • gradient ζ x + ζ x • gradient η x := by
  simp [gradient, fderiv_fun_mul (hη.differentiable (by simp) x)
    (hζ.differentiable (by simp) x)]

end CoulombSystems
