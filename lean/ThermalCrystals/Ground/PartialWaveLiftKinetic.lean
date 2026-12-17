import ThermalCrystals.Ground.PartialWaveLiftDomain
import ThermalCrystals.Ground.PartialWaveCoefficients
import ThermalCrystals.Ground.AngularHardyTransferRotation
import ThermalCrystals.Ground.PartialWaveRadialGradient

/-!
# Dirichlet energy on the weak domain of the partial-wave lift

The change of dimension transforms the radial Jacobian and derivative together.
The one-dimensional weak integration by parts cancels the cross term against the
spherical eigenvalue `d(d+1)`.
-/

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal InnerProductSpace ContDiff

namespace ThermalCrystals.Ground

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

/-- The canonical Cartesian derivative of the lifted fixed mode. -/
def partialWaveLiftGradient (d : ℕ) (Y : Fin (2*d+1))
    (f : Phys → H) (g : Fin 3 → Phys → H) (i : Fin (2*d+3)) (z : PartialWaveSpace d) : H :=
  (z i / ‖z‖) • partialWaveDerivative d (angCoeff ⟨d,Y⟩ f) (angCoeff ⟨d,Y⟩ (radialGradientField g)) ‖z‖

end ThermalCrystals.Ground
