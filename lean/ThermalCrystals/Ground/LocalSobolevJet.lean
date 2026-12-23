module

public import ThermalCrystals.Ground.HilbertSobolevJet
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Weak derivatives in an open set

`IsHilbertSobolevJetOn U p J`: the functions `J w`, for words `w` of at most `p` coordinates, are
the weak derivatives in the open set `U` of the function `J []`, and they are square integrable.
-/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal ContDiff Topology
namespace ThermalCrystals.Ground

variable {n p : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The functions `J w` are square integrable on `U`, and `J (i :: w)` is the weak derivative of
`J w` along the coordinate `i`, for smooth test functions with compact support in `U`. -/
structure IsHilbertSobolevJetOn (U : Set (Euclid n)) (p : ℕ)
    (J : List (Fin n) → Euclid n → H) : Prop where
  memLp : ∀ w, w.length ≤ p → MemLp (J w) 2 (volume.restrict U)
  weak : ∀ w, w.length < p → ∀ φ : Euclid n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ U → ∀ v : Euclid n, (∫ x, fderiv ℝ φ x v • J w x) =
      -∫ x, φ x • ∑ i, v i • J (i::w) x

end ThermalCrystals.Ground
