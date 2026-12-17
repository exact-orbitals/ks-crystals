import ThermalCrystals.Ground.OneHoleGlueAdapter
import ThermalCrystals.Ground.SignedTransportDensityPremises

/-!
# Scaling of the point trace

`spectatorPointTrace_const_smul`: scaling the Fourier family by `a` scales the point trace by
`‖a‖ ^ 2`.
-/

noncomputable section

open MeasureTheory Set Metric

namespace ThermalCrystals.Ground

open PhysicalBoundary

/-- Scaling the Fourier family scales the point trace by the squared modulus. -/
theorem spectatorPointTrace_const_smul {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (a : ℂ) (z : (Fin 3 → ℤ) → H) (θ : Cell) :
    spectatorPointTrace (fun k => a • z k) θ = ‖a‖ ^ 2 * spectatorPointTrace z θ := by
  unfold spectatorPointTrace spectatorPointValue
  have : (∑' m, UnitAddTorus.mFourier m θ • (a • z m)) =
      a • ∑' m, UnitAddTorus.mFourier m θ • z m := by
    rw [← tsum_const_smul'']
    exact tsum_congr fun m => smul_comm _ _ _
  rw [this, norm_smul, mul_pow]

end ThermalCrystals.Ground
