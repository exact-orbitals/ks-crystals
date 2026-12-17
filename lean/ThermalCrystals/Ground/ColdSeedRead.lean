import ThermalCrystals.Ground.ColdYRead
import ThermalCrystals.Ground.ColdSeedColumn

/-! # Observations of one seed on all interior windows

Choose the seed before the smaller windows and the receiver word.
Changing the outer variable determines an ambient X column even when
the observed map has a kernel.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity
attribute [local instance] GraphTransport.graphInner

variable {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Agreement at the two roots suffices. No representative or
differentiated agreement is an input to this comparison. -/
theorem readSeed {d : ℕ} {b D D' : ℝ} (I : F →L[ℝ] H) (A J : H →L[ℝ] H)
    (α : Cutoff (2*d+3)) (β : Cutoff 3)
    (sx : tsupport (⇑α) ⊆ ball 0 b) (sy : tsupport (⇑β) ⊆ ball 0 b)
    {u : PartialWaveSpace d × Phys → H}
    {U W : List (Fin (2*d+3)) → List (Fin 3) → PartialWaveSpace d × Phys → H}
    (fine : G1RetainedModeJet (d := d) b D u U)
    (wide : G1RetainedModeJet (d := d) b D' (fun z => A (J (u z))) W)
    (seed : YSeed I (topZeroBox α β (U [] []))) :
    SeedReads I A J α β (f := U [] []) seed (W []) := by
  intro χ η Ω ho flatX flatY sub v hv
  let r := receiverRow (energyValue (n := 2*d+3) I) seed.root seed.first v
  let y := maskedReceiver J χ η r
  have inside : tsupport (⇑χ) ⊆ ball 0 b := by
    intro x hx
    exact sx (subset_tsupport _ (by rw [Function.mem_support, flatX x hx]; exact one_ne_zero))
  obtain ⟨f, mf, outer, inner⟩ := SliceTransport.inXOrder_spec y
  let L := A.compLpL 2 (volume : Measure Phys)
  exact (congrArg (L.compLpL 2 (volume : Measure (PartialWaveSpace d))) inner).trans
    (observeRows (d := d) I A J α χ β ho inside sy flatX flatY fine wide seed η sub v hv f mf outer)

end ThermalCrystals.Ground.ColdGain
