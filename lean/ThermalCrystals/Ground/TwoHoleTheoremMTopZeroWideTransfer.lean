import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroWideCut
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphBox
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroXReceiver

/-! # Apply the two spatial commutators on the actual varying domain -/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal

namespace ThermalCrystals.Ground.LiftRegularity
open private swap_lp from ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphSlices

variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem local_box_read (χ : Cutoff n) (η : Cutoff 3)
    {f : Space n × Phys → H} (hf : MemLp f 2 volume) (v : Column n (Column 3 H))
    (read : ∀ᵐ x ∂(volume : Measure (Space n)), ∀ᵐ y ∂(volume : Measure Phys),
      x ∈ tsupport (⇑χ) → y ∈ tsupport (⇑η) → v x y = f (x,y)) :
    topZeroBox η χ (fun z => f z.swap) = cutColumn χ ((tagCutMap η).compLpL 2 volume v) := by
  rw [← cutColumn_compLp]
  apply Lp.ext
  filter_upwards [topZeroBox_ae η χ (swap_lp hf), read,
    (tagCutMap η).coeFn_compLpL (cutColumn χ v), cutColumn_ae χ v] with x hx rx ex cx
  change ((tagCutMap η).compLpL 2 volume (cutColumn χ v)) x =
    cutColumn η (cutColumn χ v x) at ex
  rw [ex, cx]
  apply Lp.ext
  filter_upwards [hx, rx, cutColumn_ae η (χ x • v x), Lp.coeFn_smul (χ x) (v x)]
    with y hy ry ey sy
  change (χ x • v x : Column 3 H) y = χ x • v x y at sy
  change topZeroBox η χ (fun z => f z.swap) x y = η y • χ x • f (x,y) at hy
  rw [hy, ey, sy]
  by_cases ix : x ∈ tsupport (⇑χ)
  · by_cases iy : y ∈ tsupport (⇑η)
    · rw [ry ix iy]
    · rw [image_eq_zero_of_notMem_tsupport iy, zero_smul, zero_smul]
  · rw [image_eq_zero_of_notMem_tsupport ix, zero_smul, zero_smul]

variable (I : F →L[ℝ] H) (inj : Function.Injective I)
    {B : Lp (F →L[ℝ] F) ∞ (volume : Measure Phys)}
    (T : SecondTagFormDomain (energyGraph 3 I) (secondTagVaryingPair I B))

/-- The spatial receiver cutoff on the varying fibre of the X graph. -/
def topZeroReceiverCut (η : Cutoff 3) : T.Carrier →L[ℝ] T.Carrier :=
  T.toGraph.symm.toContinuousLinearMap.comp
    ((tagCutEnergyMap I inj η).comp T.toGraph.toContinuousLinearMap)

theorem topZero_receiver_cut_value (η : Cutoff 3) :
    let J := (energyValue I).comp T.toGraph.toContinuousLinearMap
    J.comp (topZeroReceiverCut I inj T η) = (tagCutMap η).comp J := by
  intro J
  apply ContinuousLinearMap.ext
  intro w
  -- Rewrite through the stored `_apply` lemmas; never unfold the tactic-built
  -- `tagCutEnergyMap` or the `mkContinuous` cutoff definitionally.
  simp only [J, ContinuousLinearMap.comp_apply, topZeroReceiverCut, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, tagCutEnergyMap_apply, tagCutMap_apply, cutEnergy_value]

end ThermalCrystals.Ground.LiftRegularity
