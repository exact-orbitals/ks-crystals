import ThermalCrystals.Ground.PartialWaveRadialGradientBase

/-! # Hilbert-valued Cartesian Sobolev jets -/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace ThermalCrystals.Ground

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The empty word denotes the original function. Prepending a coordinate differentiates
the function represented by the remaining word. Only orders through p are constrained. -/
structure IsHilbertSobolevJet (p : ℕ) (J : List (Fin n) → EuclideanSpace ℝ (Fin n) → H) : Prop where
  memLp : ∀ w, w.length ≤ p → MemLp (J w) 2 volume
  weak : ∀ w, w.length < p → HasHilbertWeakGradientN (J w) (fun j => J (j :: w))

/-- Sum of squared L² norms, counting every ordered Cartesian derivative of the indicated order. -/
def hardyJetEnergy (J : List (Fin n) → EuclideanSpace ℝ (Fin n) → H) :
    ℕ → List (Fin n) → ℝ≥0∞
  | 0, w => ∫⁻ x, ENNReal.ofReal (‖J w x‖ ^ 2)
  | p+1, w => ∑ j, hardyJetEnergy J p (j :: w)

/-- Restrict a Cartesian jet to derivatives of a fixed component. Prepending a new index
agrees definitionally with the original ordering after concatenation on the right. -/
theorem IsHilbertSobolevJet.from_component {p i : ℕ} {J : List (Fin n) → EuclideanSpace ℝ (Fin n) → H}
    (hJ : IsHilbertSobolevJet p J) (w : List (Fin n)) (hw : i + w.length ≤ p) :
    IsHilbertSobolevJet i (fun z => J (z ++ w)) where
  memLp z hz := hJ.memLp (z ++ w) (by simp only [List.length_append]; omega)
  weak z hz := hJ.weak (z ++ w) (by simp only [List.length_append]; omega)

end ThermalCrystals.Ground
