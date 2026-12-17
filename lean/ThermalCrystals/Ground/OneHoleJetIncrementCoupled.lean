import ThermalCrystals.Ground.OneHoleJetIncrementSplitCoupling
import ThermalCrystals.Ground.OneHoleJetSphereCoupling

/-! # The sphere-coupling Taylor bound holds

`sphere_coupling_taylor_le` discharges the hypothesis `SphereCouplingTaylorBound` of the
lower-degree coupling bound `oneHoleIncrement_coupling_le`.
-/

namespace ThermalCrystals.Ground

/-- The scalar sphere-coupling Taylor bound. -/
theorem sphereCouplingTaylorBound_holds : SphereCouplingTaylorBound := by
  intro f ρ C d k hdk hf hb a i r hr hrρ
  exact sphere_coupling_taylor_le hdk hf hb a i hr hrρ

end ThermalCrystals.Ground
