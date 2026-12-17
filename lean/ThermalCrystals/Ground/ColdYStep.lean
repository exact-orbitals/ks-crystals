import ThermalCrystals.Ground.LiftGraphTransport

/-! # A derivative split in the form space

The value of the derivative is a + b. We know a preimage of a
and can lift either summand whenever we know its preimage.
Weak uniqueness supplies the missing preimage of b by subtraction.
The two lifted terms therefore add up both before and after evaluation.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity

variable {E F H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- One derivative of the root in the form space and plain preimages
of the three cutoff terms. The latter need no form derivatives. -/
def FormSplit (L : F →L[ℝ] H) (u : Column 3 H) (a : Fin 3 → Column 3 H) : Prop :=
  ∃ (q : Column 3 F) (dq : Fin 3 → Column 3 F),
    HasHilbertWeakGradientN q (fun i => dq i) ∧ L.compLpL 2 volume q = u ∧
      ∀ j, ∃ r : Column 3 F, L.compLpL 2 volume r = a j

/-- The same first rows differentiate the value and its form preimage.
P reads the preimage retained by each energy state. -/
structure FirstRows (V : E →L[ℝ] H) (P : energyGraph 3 V →L[ℝ] Column 3 F)
    (u : Column 3 H) where
  root : energyGraph 3 V
  first : Fin 3 → energyGraph 3 V
  value : energyValue V root = u
  read : ∀ j, energyValue V (first j) = energyGradient V j root
  form : HasHilbertWeakGradientN (P root) (fun j => P (first j))

/-- Lift one value, retaining the form column that produced it. -/
def Lifts (V : E →L[ℝ] H) (P : energyGraph 3 V →L[ℝ] Column 3 F) (L : F →L[ℝ] H)
    (v : Column 3 H) : Prop :=
  ∀ r : Column 3 F, L.compLpL 2 volume r = v →
    ∃ z : energyGraph 3 V, P z = r ∧ energyValue V z = v

/-- Both summands in the product rule are lifted using only the
first-order graph. All comparisons use the same evaluation L. -/
theorem firstOfSplit (V : E →L[ℝ] H) (P : energyGraph 3 V →L[ℝ] Column 3 F)
    (L : F →L[ℝ] H) (u : Column 3 H) (a b : Fin 3 → Column 3 H)
    (form : FormSplit L u a)
    (root : ∀ q : Column 3 F, L.compLpL 2 volume q = u →
      ∃ w : energyGraph 3 V, P w = q ∧ energyValue V w = u ∧
        ∀ j, energyGradient V j w = a j + b j)
    (left : ∀ j, Lifts V P L (a j)) (right : ∀ j, Lifts V P L (b j)) :
    Nonempty (FirstRows V P u) := by
  obtain ⟨q, dq, weak, eq, pre⟩ := form
  obtain ⟨w, pw, val, dy⟩ := root q eq
  have read (j : Fin 3) : L.compLpL 2 volume (dq j) = energyGradient V j w :=
    GraphTransport.gradient_eq (weakGradient_fiber L q dq weak)
      (energyValue_gradient V w) (eq.trans val.symm) j
  have step (j : Fin 3) :
      ∃ z : energyGraph 3 V, P z = dq j ∧ energyValue V z = energyGradient V j w := by
    obtain ⟨r, hr⟩ := pre j
    have rest : L.compLpL 2 volume (dq j - r) = b j := by
      rw [map_sub, read, hr, dy, add_sub_cancel_left]
    obtain ⟨s, ps, hs⟩ := left j r hr
    obtain ⟨t, pt, ht⟩ := right j (dq j - r) rest
    exact ⟨s + t, by rw [map_add, ps, pt, add_comm, sub_add_cancel],
      by rw [map_add, hs, ht, dy]⟩
  choose dw proj deriv using step
  refine ⟨⟨w, dw, val, deriv, ?_⟩⟩
  simp only [pw, proj]
  exact weak

end ThermalCrystals.Ground.ColdGain
