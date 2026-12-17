import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerWord
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Root
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroG1Combine
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterRhs

/-! # Keep the negative predecessor flux separate from the observed source -/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity

variable {n p : ℕ} {Q E H : Type}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "Z" => Space n × Phys
local notation "Sheet" => List (Fin n) → List (Fin 3) → Z → H
local notation "IdH" => ContinuousLinearMap.id ℝ H

private theorem letter_zero_slice :
    topZeroSlices (fun _ : Z => (0 : H)) = 0 := by
  have m : MemLp (fun _ : Z => (0 : H)) 2 volume := MemLp.zero
  apply Lp.ext
  filter_upwards [topZeroSlices_ae m,Lp.coeFn_zero (Column 3 H) 2 (volume : Measure (Space n))]
    with x h e
  rw [e]
  exact Lp.ext (h.trans (Lp.coeFn_zero H 2 volume).symm)

set_option maxHeartbeats 650000 in
private theorem letter_separate (hn : 2 < n) (κ ζ C : ℝ) (ω : Cutoff 3) (k : Fin 3)
    (y : Z → H) (W : Fin 3 → Column n (energyGraph 3 IdH)) (DX : Fin n → Column n (Column 3 H)) :
    m1LetterOrdinary hn κ ζ C ω k y W DX =
      (tagCutMap ω).compLpL 2 volume (topZeroSlices y) +
        m1LetterOrdinary hn κ ζ C ω k (fun _ => 0) W DX := by
  simp only [m1LetterOrdinary,letter_zero_slice,zero_add,map_add,map_sub]
  abel

end ThermalCrystals.Ground.LiftRegularity
