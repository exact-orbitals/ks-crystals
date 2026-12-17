import ThermalCrystals.Ground.LiftWeightedIMS

/-! # Differentiate the frozen receiver form using the matched kinetic jet -/

noncomputable section
open MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace ContDiff ENNReal

namespace ThermalCrystals.Ground.LiftRegularity

variable {m : ℕ}

private def xTest (i : Fin m) (φ : Space m → ℝ) (x : Space m) : ℝ :=
  fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))

variable {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem integration_by_parts_x (f : Column m H) (q : Fin m → Column m H)
    (weak : HasHilbertWeakGradientN f (fun j => q j))
    (φ : Space m → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (i : Fin m) :
    (∫ x, φ x • q i x) = -(∫ x, xTest i φ x • f x) := by
  have h := weak φ hs hc (EuclideanSpace.single i 1)
  simpa [xTest, ite_smul] using congrArg Neg.neg h.symm

open private probe_fiber from ThermalCrystals.Ground.LiftTransverseMask

end ThermalCrystals.Ground.LiftRegularity
