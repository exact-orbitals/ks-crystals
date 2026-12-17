import ThermalCrystals.GibbsGatedRadialLaw
import ThermalCrystals.GibbsExteriorSampling
import ThermalCrystals.GibbsCountMoment
import ThermalCrystals.NewtonPoint

/-! # The neutral tagged comparison on the successful physical count event -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ThermalCrystals.PhysicalBoundary
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

/-- A high inner count, capped outer count and empty boundary strip on the
same labelled electron configuration. -/
def radialCountEvent {n : ℕ} (U V strip : Set Cell) (K cap : ℝ) : Set (SectorConfig n) :=
  {x | K ≤ taggedCount U x ∧ taggedCount V x ≤ cap ∧ taggedCount strip x = 0}

theorem measurableSet_radialCountEvent {n : ℕ} {U V strip : Set Cell}
    (hU : MeasurableSet U) (hV : MeasurableSet V) (hstrip : MeasurableSet strip) (K cap : ℝ) :
    MeasurableSet (radialCountEvent (n:=n) U V strip K cap) :=
  (measurableSet_le measurable_const (measurable_taggedCount hU)).inter
    ((measurableSet_le (measurable_taggedCount hV) measurable_const).inter
      (measurableSet_eq_fun (measurable_taggedCount hstrip) measurable_const))

end ThermalCrystals.PhysicalBoundary
