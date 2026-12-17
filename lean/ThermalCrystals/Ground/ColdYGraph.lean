import ThermalCrystals.Ground.ColdYRow

/-! # First Y derivatives in the X energy space

Apply the form-space split to the two terms of the product rule.
The second term uses a single letter of the same kinetic jet.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity
attribute [local instance] GraphTransport.graphInner

variable {n p : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "Sheet" => List (Fin n) → List (Fin 3) → Space n × Phys → H

/-- A single weak derivative in the form space at η. Its differentiated
cutoffs require only preimages of the value. -/
def HasFormRows (I : F →L[ℝ] H) (χ : Cutoff n) (η : Cutoff 3) (f : Space n × Phys → H) : Prop :=
  FormSplit (I.compLpL 2 (volume : Measure (Space n))) (topZeroBox χ η f)
    (fun j => topZeroBox χ (cutDeriv j η) f)

/-- The derivative of a lifted box is used only at the root. Both
summands of its product rule use the same lift with the gradient
forgotten. Keep the graph space abstract throughout this step. -/
private theorem firstOfBoxes {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (V : E →L[ℝ] H) (P : energyGraph 3 V →L[ℝ] Column 3 F) (L : F →L[ℝ] H)
    (box : Cutoff 3 → List (Fin 3) → Column 3 H) (η : Cutoff 3)
    (form : FormSplit L (box η []) (fun j => box (cutDeriv j η) []))
    (row : ∀ (ω : Cutoff 3) (v : List (Fin 3)), v.length < 2 →
      ∀ q : Column 3 F, L.compLpL 2 volume q = box ω v →
        ∃ w : energyGraph 3 V, P w = q ∧ energyValue V w = box ω v ∧
          ∀ j, energyGradient V j w = box (cutDeriv j ω) v + box ω (j :: v)) :
    Nonempty (FirstRows V P (box η [])) := by
  have lift (ω : Cutoff 3) (v : List (Fin 3)) (hv : v.length < 2) :
      Lifts V P L (box ω v) := by
    intro q eq
    obtain ⟨w, pre, val, _⟩ := row ω v hv q eq
    exact ⟨w, pre, val⟩
  exact firstOfSplit V P L (box η []) (fun j => box (cutDeriv j η) [])
    (fun j => box η [j]) form (row η [] (by decide))
    (fun j => lift (cutDeriv j η) [] (by decide))
    (fun j => lift η [j] (Nat.lt_succ_self 1))

/-- Build the Y seed using X order one and Y order two. -/
theorem seedOfJet (I : F →L[ℝ] H) (χ : Cutoff n) (η : Cutoff 3)
    {U : Sheet} (kin : IsMixedSobolevJet (p+1) 2 U) (form : HasFormRows I χ η (U [] [])) :
    Nonempty (YSeed I (topZeroBox χ η (U [] []))) :=
  firstOfBoxes (energyValue (n := n) I) (formColumn (n := n) I)
    (I.compLpL 2 (volume : Measure (Space n)))
    (fun ω v => topZeroBox χ ω (U [] v)) η form
    (fun ω => liftYRow (n := n) (p := p) I χ ω (U := U) kin)

end ThermalCrystals.Ground.ColdGain
