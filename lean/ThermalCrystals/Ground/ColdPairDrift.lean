import ThermalCrystals.Ground.LiftModeDrift

noncomputable section
set_option autoImplicit false
open MeasureTheory

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity
attribute [local instance] GraphTransport.graphInner

/-- The k derivative of the radial drift, taken on the three kinetic
columns of the first Y derivatives. The tensor and both row estimates
use this same column before applying the outer j cutoff. -/
def pairDriftColumn {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ζ : ℝ) (k : Fin 3) (g : Fin 3 → Column n (energyGraph 3 (ContinuousLinearMap.id ℝ H))) :
    Column n (Column 3 H) :=
  ∑ t, (m1DriftStep (ContinuousLinearMap.id ℝ H) ζ t k).compLpL 2 volume (g t)

end ThermalCrystals.Ground.ColdGain
