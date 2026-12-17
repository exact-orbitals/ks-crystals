import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterTowerDrift
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Actions
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Pair
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Gate
import ThermalCrystals.Ground.TheoremJSecondTraceMask
import ThermalCrystals.Ground.TwoHoleTheoremMWeights
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterTowerRead
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterTowerSource
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1FluxDrift
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1ModeProbe
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterTest
import ThermalCrystals.Ground.LiftReceiverProbe
import ThermalCrystals.Ground.LiftSliceTransport
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Squared
import ThermalCrystals.Ground.LiftModeTensor
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroG1Chart

/-! # Match the two kinetic orders on the same receiver chart -/

noncomputable section
open MeasureTheory Set Filter
namespace ThermalCrystals.Ground.LiftRegularity
open private m1_box_ae from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Pair

variable {n p : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "Z" => Space n × Phys
local notation "IdH" => ContinuousLinearMap.id ℝ H

private theorem tower_box_congr (ξ : Cutoff n) (η : Cutoff 3)
    {O : Set Z} (ho : IsOpen O) (sub : tsupport (⇑ξ) ×ˢ tsupport (⇑η) ⊆ O)
    {f g : Z → H} (mf : MemLp f 2 volume) (mg : MemLp g 2 volume)
    (e : f =ᵐ[volume.restrict O] g) : m1_box ξ η f = m1_box ξ η g := by
  rw [EventuallyEq,ae_restrict_iff' ho.measurableSet,Measure.volume_eq_prod] at e
  apply Lp.ext
  filter_upwards [m1_box_ae ξ η mf,m1_box_ae ξ η mg,Measure.ae_ae_of_ae_prod e] with x a b c
  apply Lp.ext
  filter_upwards [a,b,c] with y u v w
  rw [u,v]
  by_cases hx : x ∈ tsupport (⇑ξ)
  · by_cases hy : y ∈ tsupport (⇑η)
    · rw [w (sub ⟨hx,hy⟩)]
    · simp only [image_eq_zero_of_notMem_tsupport hy,zero_smul]
  · simp only [image_eq_zero_of_notMem_tsupport hx,zero_smul,smul_zero]

end ThermalCrystals.Ground.LiftRegularity
