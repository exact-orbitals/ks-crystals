import ThermalCrystals.Ground.LiftSignedTensor
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroG1Cut
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1StepTensor
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Pair
import ThermalCrystals.Ground.LiftInteriorSquaredMask

/-! # From the once-weighted X tensor to every squared graph test -/

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace ENNReal

namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The resulting equation has the exact boxed external source of
m1_weighted_receiver_all_words. The chart error is on the ordinary
side and the flux is cut without any derivative in X. -/
theorem m1_receiver_box_equation (I : F →L[ℝ] Column 3 H) (inj : Function.Injective I)
    (A : F →L[ℝ] F) (P : Column 3 H →L[ℝ] Column 3 H) (cmp : I.comp A = P.comp I)
    (sym : P.toLinearMap.IsSymmetric) {Ω : Set (Space n)} (ho : IsOpen Ω)
    (χ : Cutoff n) (sub : tsupport (⇑χ) ⊆ Ω) (η : Cutoff 3)
    (w : energyGraph n I) (Y : Space n × Phys → H) (G : Column n (Column 3 H)) (S : Column n F)
    (law : M1ReceiverXTensor I A Ω w
      ((tagCutMap η).compLpL 2 volume (topZeroSlices Y) + G) S) :
    M1ReceiverEquation I A P cmp (cutEnergy I χ w)
      (m1_box χ η Y + (cutColumn χ G - P.compLpL 2 volume (chartError I χ w)))
      (cutColumn χ S) := by
  let Z := (tagCutMap η).compLpL 2 volume (topZeroSlices Y)
  have cut : cutColumn χ (Z + G) = m1_box χ η Y + cutColumn χ G :=
    (tagCutMap χ).map_add Z G
  have e := m1_receiver_x_extend I inj A P cmp sym ho χ sub w (Z + G) S law
  rw [cut, add_sub_assoc] at e
  exact e

end ThermalCrystals.Ground.LiftRegularity
