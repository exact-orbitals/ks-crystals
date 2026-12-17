import ThermalCrystals.Ground.OneHoleJetLiftLocalWordSix

/-! # The physical drift and cutoff for quadratic and cubic rows

The previous H⁶ estimates are used on a common radial pad. The original
cutoff enters the test literally. The two radii are chosen before the cell.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal
open private LiftRegularity.cutoff_smaller_radius from
  ThermalCrystals.Ground.PhysicalGroundFirstGainSourceGauge
open private LiftRegularity.order_sub from ThermalCrystals.Ground.OneHoleJetLiftLocalFiveSource

/-- Where the cut is one the column is unchanged. Stated for any fibre so that
the smul identity does not meet the physical instances. -/
theorem cutColumn_eq_of_one {m : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (τ : Cutoff m) (U : Column m H) :
    ∀ᵐ x ∂volume, τ x = 1 → cutColumn τ U x = U x := by
  filter_upwards [cutColumn_ae τ U] with x r one
  rw [r, one, one_smul]

end ThermalCrystals.Ground
