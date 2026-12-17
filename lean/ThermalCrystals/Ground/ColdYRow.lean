import ThermalCrystals.Ground.ColdYColumn
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphBox

/-! # One kinetic row lifted with its chosen form column -/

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

/-- Retain the preimage and the Y derivative of the box. Its X
derivatives have already served to establish graph membership. -/
private theorem keepYRow {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (V : E →L[ℝ] H) (P : energyGraph 3 V →L[ℝ] Column 3 F) (L : F →L[ℝ] H)
    (read : ∀ w, energyValue V w = L.compLpL 2 volume (P w))
    (q : Column 3 F) (u : Column 3 H) (du : Fin 3 → Column 3 H)
    (ev : L.compLpL 2 volume q = u) {extra : energyGraph 3 V → Prop}
    (box : ∃ w : energyGraph 3 V, P w = q ∧ extra w ∧ ∀ j, energyGradient V j w = du j) :
    ∃ w : energyGraph 3 V, P w = q ∧ energyValue V w = u ∧
      ∀ j, energyGradient V j w = du j := by
  obtain ⟨w, pre, _, grad⟩ := box
  exact ⟨w, pre, (read w).trans ((congrArg (L.compLpL 2 (volume : Measure Phys)) pre).trans ev),
    grad⟩

/-- The root and a first letter both have enough kinetic regularity
for a single lift. Only the preimage of the value is needed. -/
theorem liftYRow (I : F →L[ℝ] H) (χ : Cutoff n) (ω : Cutoff 3)
    {U : Sheet} (kin : IsMixedSobolevJet (p+1) 2 U) (v : List (Fin 3)) (hv : v.length < 2)
    (q : Column 3 (Column n F))
    (eq : (I.compLpL 2 (volume : Measure (Space n))).compLpL 2 volume q =
      topZeroBox χ ω (U [] v)) :
    let V := energyValue (n := n) I
    ∃ w : energyGraph 3 V, formColumn (n := n) I w = q ∧ energyValue (n := 3) V w = topZeroBox χ ω (U [] v) ∧
      ∀ j, energyGradient (n := 3) V j w =
        topZeroBox χ (cutDeriv j ω) (U [] v) + topZeroBox χ ω (U [] (j :: v)) := by
  intro V
  have hx : 0 < p+1 := Nat.succ_pos p
  have hy : ∀ j : Fin 3, (j :: v).length ≤ 2 := fun _ => hv
  have box := topZero_graph_of_box_column (n := n) I χ ω
    (T := q) (f := U [] v)
    (dx := fun i => U [i] v) (dy := fun j => U [] (j :: v))
    (kin.memLp [] v hx.le hv.le)
    (fun i => kin.memLp [i] v hx hv.le)
    (fun j => kin.memLp [] (j :: v) hx.le (hy j))
    (kin.weakX [] v hx hv.le) (kin.weakY [] v hx.le hv) eq
  exact keepYRow V (formColumn (n := n) I) (I.compLpL 2 (volume : Measure (Space n)))
    (formColumn_value (n := n) I) q (topZeroBox χ ω (U [] v))
    (fun j => topZeroBox χ (cutDeriv j ω) (U [] v) + topZeroBox χ ω (U [] (j :: v))) eq box

end ThermalCrystals.Ground.ColdGain
