import ThermalCrystals.Ground.OneHoleJetLiftModeStep
import ThermalCrystals.Ground.OneHoleJetLiftModeFour
import ThermalCrystals.Ground.PhysicalModeRadialMultiplier

/-! # Only the projected double Laplacian needs a new radial derivative

For A = 1 − Δ/2 write u, v = Au, z = Av. The twice-shifted trace
differs from the top term (u−v)−(v−z) by 2v−u. Both lower terms
already have two projected derivatives from the global graph laws.
-/

noncomputable section
open MeasureTheory Metric
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open private realModeCoefficient_sub from ThermalCrystals.Ground.PhysicalModeRadialMultiplier
open private source_sub from ThermalCrystals.Ground.OneHoleJetLiftWeakColumns

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
private local instance modeTopRealInner : InnerProductSpace ℝ H := InnerProductSpace.complexToReal

private theorem raw_sub (d : ℕ) (a : Fin (2*d+1)) (u v : Column 3 H) :
    oneHoleRawMode d a (u-v) = oneHoleRawMode d a u - oneHoleRawMode d a v := by
  apply Lp.ext
  filter_upwards [jetColumn_ae (realMode_form_mass d a (u-v)).1,
    jetColumn_ae (realMode_form_mass d a u).1,jetColumn_ae (realMode_form_mass d a v).1,
    Lp.coeFn_sub (oneHoleRawMode d a u) (oneHoleRawMode d a v),
    ae_lifted_radius d (realModeCoefficient_sub ⟨d,a⟩ u v)] with X t p q sub h
  rw [sub,Pi.sub_apply]
  unfold oneHoleRawMode
  rw [t,p,q,h,smul_sub]

variable [TopologicalSpace.SeparableSpace H]

end ThermalCrystals.Ground.LiftRegularity
