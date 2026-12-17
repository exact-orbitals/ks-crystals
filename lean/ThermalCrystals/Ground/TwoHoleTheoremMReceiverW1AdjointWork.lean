import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1ModeGate
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1StepTranspose
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1BaseSource
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroDifferenceRows
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroXReceiver

/-! # The one-sided kinetic work of the signed first receiver equation -/

noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity
open private differenceMap from ThermalCrystals.Ground.TwoHoleTheoremMTopZeroDifferenceRows
open private x_component from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1BaseSource

variable {n : ℕ} {H Q : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
local notation "IdH" => ContinuousLinearMap.id ℝ H

/-- The ordinary RHS is a single L² column, so its norm is an admissible
cell-local p. Use the padded first rows W and their padded X derivative
DX at k. Y is the already observed sharp-source jet at [] [k].
The drift differentiates the uncut product. Both kinetic cut errors
are subtracted only after that differentiation. -/
def m1AdjointRhs (hn : 2 < n) (κ ζ C : ℝ) (χ : Cutoff n) (ω : Cutoff 3)
    (k : Fin 3) (Y : Space n × Phys → H)
    (W : Fin 3 → Column n (energyGraph 3 IdH)) (DX : Fin n → Column n (Column 3 H)) :
    Column n (Column 3 H) :=
  let V : energyGraph 3 IdH →L[ℝ] Column 3 H := energyValue (n := 3) IdH
  let v : Column n (Column 3 H) := V.compLpL 2 (volume : Measure (Space n)) (W k)
  let X : Column n (Column 3 H) := ∑ i : Fin n, x_component hn κ i (DX i)
  let T : Column n (Column 3 H) := ∑ t : Fin 3, (m1DriftStep IdH ζ t k).compLpL 2 volume (W t)
  let L : Column n (Column 3 H) := ∑ i : Fin n, (cutColumn (cutDeriv i χ) (DX i) +
    (1/2 : ℝ) • cutColumn (cutDeriv i (cutDeriv i χ)) v)
  let G := topZeroSlices Y + (κ^2/2 + (C + ζ^2/2)) • v - X - T
  (tagCutMap ω).compLpL 2 volume (cutColumn χ G - L) -
    cutColumn χ ((topZeroChartErrorMap IdH ω).compLpL 2 volume (W k))


end ThermalCrystals.Ground.LiftRegularity
