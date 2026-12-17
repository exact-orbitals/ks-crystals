import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerPhysical
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerWord
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Root
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroG1Combine
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1EmptyTowerSource
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterProjection
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroWideField
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerLetter
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerPairEntry
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Form

/-! # The terminal estimate at a lower receiver order pays its Q column -/

noncomputable section
open MeasureTheory
namespace ThermalCrystals.Ground.LiftRegularity
open private letter_projection_injective from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterProjection

attribute [local instance] GraphTransport.graphInner

variable {n p : ℕ} {Q H : Type}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The graph estimate already paid for the lower word controls any
Q representative of its measured value. Only the base column must
be identified. No inverse bound for the evaluation is used. -/
theorem m1_window_lower_rows (I : Q →L[ℝ] H) (inj : Function.Injective I)
    {C : ℝ} {v : Column n (Column 3 H)} (paid : M1TowerTerminal I p C v)
    (u : Column n (Column 3 Q))
    (eq : (I.compLpL 2 (volume : Measure Phys)).compLpL 2 volume u = v) :
    TopZeroHasRows p u (fun _ => C) := by
  let I₃ := I.compLpL 2 (volume : Measure Phys)
  let J := energyValue (n := 3) I
  let R := energyTransverse (n := 3) I
  have hi : Function.Injective I₃ := letter_projection_injective I inj
  refine Exists.elim paid fun U hU => ?_
  have base := hU.1
  have grad := hU.2.1
  have get := hU.2.2.2
  have select (a : List (Fin n)) : ∃ z : energyGraph n J, a.length ≤ p →
      energyValue J z = U a ∧ ‖z‖ ≤ C := by
    by_cases h : a.length ≤ p
    · exact (get a h).elim fun z hz => ⟨z,fun _ => ⟨hz.1,hz.2.1⟩⟩
    · exact ⟨0,fun ha => (h ha).elim⟩
  choose z hz using select
  let f := fun a => R.compLpL 2 volume (energyTransverse J (z a))
  have read (a : List (Fin n)) (ha : a.length ≤ p) : I₃.compLpL 2 volume (f a) = U a := by
    unfold f
    rw [fiber_comp]
    exact (hz a ha).1
  refine ⟨f,letter_projection_injective I₃ hi ((read [] (by simp)).trans (base.trans eq.symm)),?_,?_⟩
  · intro a ha
    apply weakGradient_of_injective_fiber I₃ hi
    have edge (i : Fin n) : I₃.compLpL 2 volume (f (i::a)) = U (i::a) :=
      read _ (by simpa using ha)
    simp only [read a ha.le,edge]
    exact grad a (by omega)
  · intro a ha
    have bd : ‖energyTransverse J (z a)‖ ≤ ‖z a‖ := WithLp.norm_fst_le _ (z a).val
    exact (R.norm_compLp_le _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (energyTransverse_norm_le I)).trans (bd.trans (hz a ha).2))

end ThermalCrystals.Ground.LiftRegularity
