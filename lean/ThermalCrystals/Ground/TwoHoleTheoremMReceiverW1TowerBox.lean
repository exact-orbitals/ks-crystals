import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerTerminal
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TightRectangle
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Pair

/-! # Recover the last X value without pricing the raw weighted lift -/

noncomputable section
open MeasureTheory Metric Filter Set
open scoped InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity
open private term_le_total from ThermalCrystals.Ground.TwoHoleTheoremMTopZeroG1Drift
open private m1_box_ae from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Pair
open private tower_box_congr from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerMatch

variable {n d : ℕ} {H F : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
local notation "Z" => Space n × Phys
local notation "Sheet" => List (Fin n) → List (Fin 3) → Z → H

/-- The two forcing envelopes g and s include the cut commutators.
The ordinary envelope is added to the G1 box price just once. -/
def m1TowerPrice (p : ℕ) (D : ℝ) (g s : List (Fin 3) → List (Fin n) → ℝ)
    (u l : List (Fin n) → ℝ) : ℝ :=
  topZeroWordSum 2 fun v => topZeroWordSum (p+1) fun w =>
    let a := m1ReceiverPrice D (g v) (s v) u l w
    max (u w) (max a (Real.sqrt 2 * a))

theorem m1_tower_price_bound (p : ℕ) (D : ℝ) (g s : List (Fin 3) → List (Fin n) → ℝ)
    (u l : List (Fin n) → ℝ) (v : List (Fin 3)) (hv : v.length ≤ 2)
    (w : List (Fin n)) (hw : w.length ≤ p+1) :
    let C := m1TowerPrice p D g s u l
    u w ≤ C ∧ m1ReceiverPrice D (g v) (s v) u l w ≤ C ∧
      Real.sqrt 2 * m1ReceiverPrice D (g v) (s v) u l w ≤ C := by
  let f := fun t b =>
    let a := m1ReceiverPrice D (g t) (s t) u l b
    max (u b) (max a (Real.sqrt 2 * a))
  have h := (term_le_total (p+1) (f v) w hw).trans
    (term_le_total 2 (fun t => topZeroWordSum (p+1) (f t)) v hv)
  exact ⟨(max_le_iff.mp h).1,max_le_iff.mp (max_le_iff.mp h).2⟩

end ThermalCrystals.Ground.LiftRegularity
