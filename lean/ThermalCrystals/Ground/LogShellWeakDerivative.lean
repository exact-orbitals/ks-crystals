import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! # Hilbert-valued weak derivatives in the log-radius coordinate -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace ThermalCrystals.Ground

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Distributional derivative in s = log r, tested against scalar functions compactly
supported inside the specified interval. Both Bochner integrals use Lebesgue measure ds. -/
def HasLogShellDerivativeOn (I : Set ℝ) (u du : ℝ → H) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ I →
    ∫ s, deriv φ s • u s = -∫ s, φ s • du s

theorem HasLogShellDerivativeOn.mono {I K : Set ℝ} {u du : ℝ → H}
    (h : HasLogShellDerivativeOn I u du) (hKI : K ⊆ I) : HasLogShellDerivativeOn K u du :=
  fun φ hd hc hs => h φ hd hc (hs.trans hKI)

end ThermalCrystals.Ground
