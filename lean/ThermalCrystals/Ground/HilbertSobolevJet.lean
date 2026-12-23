module

public import ThermalCrystals.Ground.PartialWaveRadialGradientBase

/-! # Weak derivatives in `L²` of functions with values in a Hilbert space -/

@[expose] public noncomputable section
open MeasureTheory
open scoped ENNReal

namespace ThermalCrystals.Ground

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A family of `L²` functions indexed by words of coordinates. The empty word stands for the
function, and the word `j :: w` for the weak derivative along `j` of the member at `w`. Only words
of length at most `p` are constrained. -/
structure IsHilbertSobolevJet (p : ℕ) (J : List (Fin n) → EuclideanSpace ℝ (Fin n) → H) : Prop where
  memLp : ∀ w, w.length ≤ p → MemLp (J w) 2 volume
  weak : ∀ w, w.length < p → HasHilbertWeakGradientN (J w) (fun j => J (j :: w))

/-- The sum of the squared `L²` norms of the derivatives along all words of a given length. -/
def hardyJetEnergy (J : List (Fin n) → EuclideanSpace ℝ (Fin n) → H) :
    ℕ → List (Fin n) → ℝ≥0∞
  | 0, w => ∫⁻ x, ENNReal.ofReal (‖J w x‖ ^ 2)
  | p+1, w => ∑ j, hardyJetEnergy J p (j :: w)

/-- The derivatives of a fixed member of the family form a family of the remaining order. -/
theorem IsHilbertSobolevJet.from_component {p i : ℕ} {J : List (Fin n) → EuclideanSpace ℝ (Fin n) → H}
    (hJ : IsHilbertSobolevJet p J) (w : List (Fin n)) (hw : i + w.length ≤ p) :
    IsHilbertSobolevJet i (fun z => J (z ++ w)) where
  memLp z hz := hJ.memLp (z ++ w) (by simp only [List.length_append]; omega)
  weak z hz := hJ.weak (z ++ w) (by simp only [List.length_append]; omega)

end ThermalCrystals.Ground
