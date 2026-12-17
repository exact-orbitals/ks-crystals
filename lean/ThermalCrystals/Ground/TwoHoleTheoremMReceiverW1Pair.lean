import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroG1Rows
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroG1Cut
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Read
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Gain
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroG1Combine
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphLocal

/-! # The two receiver successors at the physical ordered X word -/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal

universe u

namespace ThermalCrystals.Ground.LiftRegularity
variable {n p : ℕ} {H Q : Type u}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

local instance m1PairInner (I : Q →L[ℝ] H) : InnerProductSpace ℝ (energyGraph 3 I) :=
  Submodule.innerProductSpace (energyGraph 3 I)

private theorem m1_box_ae (χ : Cutoff n) (η : Cutoff 3) {f : Space n × Phys → H}
    (hf : MemLp f 2 volume) :
    ∀ᵐ x ∂(volume : Measure (Space n)), ∀ᵐ y ∂(volume : Measure Phys),
      m1_box χ η f x y = η y • χ x • f (x,y) := by
  have swapBox : topZeroBox η χ (fun z => f z.swap) =
      (tagCutMap (H := H) η).compLpL 2 volume (cutColumn χ (topZeroSlices f)) := by
    simp only [topZeroBox, topZeroOuter, Prod.swap_swap]
  have h : m1_box χ η f = topZeroBox η χ (fun z => f z.swap) :=
    (swapBox.trans (cutColumn_compLp (tagCutMap (H := H) η) χ (topZeroSlices f))).symm
  have ms : MeasurePreserving Prod.swap
      (volume : Measure (Phys × Space n)) (volume : Measure (Space n × Phys)) := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap
  have read := topZeroBox_ae η χ (hf.comp_measurePreserving ms)
  filter_upwards [read] with x hx
  filter_upwards [hx] with y hy
  exact (congrArg (fun u : Column n (Column 3 H) => u x y) h).trans hy

end ThermalCrystals.Ground.LiftRegularity
