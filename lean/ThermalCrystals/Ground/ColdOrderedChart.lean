import ThermalCrystals.Ground.ColdOrderedEdges
import ThermalCrystals.Ground.ColdChartGain
import ThermalCrystals.Ground.ColdCountData
import Mathlib.Data.Set.Finite.List

/-! # The chart from the next measured X order

Only the new X words enter the maximum. The incoming jet already
bounds every shorter word. The receiver dimension stays three.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Set Filter

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity

local notation "Word" => List (Fin 3)
variable {L D r s : ℝ}

/-- Take the maximum over the new X words and all receiver words. -/
def chartRowsBound {n : ℕ} (p : ℕ) (win : CountWindows L n) (D : ℝ)
    (b : Word → List (Fin n) → ℝ) : ℝ :=
  chartBound n p win.positive D
    (sSup (Set.image2 b {v | v.length ≤ 2} {w | w.length = p+1}))

variable {d p : ℕ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "N" => 2*d+3
local notation "Z" => PartialWaveSpace d × Phys
local notation "Sheet" => List (Fin N) → Word → Z → K

/-- At source order p, the measured rows give the new X edges of
order p+2. The old words, physical mode and profile come from one jet. -/
theorem chartFromRows (win : CountWindows L N) {f : Z → K} {U : Sheet}
    (jet : IsMixedSobolevJet (p+1) 2 U) (cap : mixedJetNormSq U (p+1) 2 ≤ D^2)
    (mode : U [] [] =ᵐ[volume.restrict (ball 0 L)] f)
    (radial : ∃ t : ℝ × Phys → K, ∀ᵐ z ∂(volume : Measure Z).restrict (ball 0 L),
      U [] [] z = t (‖z.1‖, z.2))
    (b : Word → List (Fin N) → ℝ)
    (rows : ∀ v : Word, v.length ≤ 2 →
      TopZeroHasRows (p+2) (m1_box win.χ win.η (U [] v)) (b v)) :
    ∃ V, TopZeroChartJet (d := d) (p+2) (chartRowsBound (p+1) win D b) (L/2) (L/2) f V := by
  unfold chartRowsBound
  refine chartStep (d := d) (p := p+1) win.positive jet cap mode radial ?_
  refine orderedLastEdges win.χ win.η win.x_one win.y_one jet ?_
  intro v hv
  refine ⟨b v, rows v hv, ?_⟩
  intro w hw i
  have fin := Set.Finite.image2 b (List.finite_length_le (Fin 3) 2)
    (List.finite_length_eq (Fin N) (p+2))
  exact le_csSup fin.bddAbove ⟨v, hv, i::w, by simp [hw], rfl⟩

/-- Apply the gain to a chart on a larger product of balls. -/
theorem orderedChart (win : CountWindows L N) (lr : L ≤ r) (ls : L ≤ s)
    {f : Z → K} {U : Sheet} (tight : TopZeroChartJet (d := d) (p+1) D r s f U)
    (b : Word → List (Fin N) → ℝ)
    (rows : ∀ v : Word, v.length ≤ 2 →
      TopZeroHasRows (p+2) (m1_box win.χ win.η (U [] v)) (b v)) :
    ∃ V, TopZeroChartJet (d := d) (p+2) (chartRowsBound (p+1) win D b) (L/2) (L/2) f V := by
  obtain ⟨jet, cap, ⟨t, radial⟩, mode⟩ := tight
  refine chartFromRows (d := d) (p := p) win jet cap ?_ ⟨t, ae_restrict_of_ae radial⟩ b rows
  apply (ae_restrict_iff' measurableSet_ball).mpr
  filter_upwards [mode] with z hz h
  rw [← ball_prod_same] at h
  exact hz (ball_subset_ball lr h.1) (ball_subset_ball ls h.2)

end ThermalCrystals.Ground.ColdGain
