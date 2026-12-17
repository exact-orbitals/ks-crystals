import ThermalCrystals.Ground.ColdOrderedChart
import ThermalCrystals.Ground.MixedRetainedMode

/-! # A chart from a retained mode and its measured rows

The incoming tight jet and the radial profile of the wide sheet
supply the lower X orders. The measured rows supply order d+2.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity

variable {L : ℝ}
local notation "Word" => List (Fin 3)

/-- At each degree the tight jet has X order d+1. The local
profile belongs to the wide sheet, so apply the tight mask to it. -/
theorem retainedChart {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (win : CountWindows L (2*d+3)) {b C : ℝ} (hLb : L ≤ b) (T : H →L[ℝ] H)
    {f : PartialWaveSpace d × Phys → H}
    {U : List (Fin (2*d+3)) → Word → PartialWaveSpace d × Phys → H}
    (tight : G1RetainedModeJet (d := d) b C f (fun w v z => T (U w v z)))
    (radial : ∃ t : ℝ × Phys → H,
      ∀ᵐ z ∂(volume : Measure (PartialWaveSpace d × Phys)).restrict (ball 0 b),
        U [] [] z = t (‖z.1‖, z.2))
    (cost : Word → List (Fin (2*d+3)) → ℝ)
    (rows : ∀ v : Word, v.length ≤ 2 →
      TopZeroHasRows (d+2) (m1_box win.χ win.η (fun z => T (U [] v z))) (cost v)) :
    ∃ V, TopZeroChartJet (d := d) (d+2) (chartRowsBound (d+1) win C cost) (L/2) (L/2) f V := by
  refine chartFromRows (d := d) (p := d) win tight.1 tight.2.1
    (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hLb) tight.2.2) ?_ cost rows
  obtain ⟨t, eq⟩ := radial
  refine ⟨fun z => T (t z), ?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hLb) eq] with z hz
  exact congrArg T hz

end ThermalCrystals.Ground.ColdGain
