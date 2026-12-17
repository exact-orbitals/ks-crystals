import ThermalCrystals.Ground.TwoHoleTailLeavesStatements
import ThermalCrystals.Ground.LiftJointRepresentative

noncomputable section

open MeasureTheory Set ENNReal

namespace ThermalCrystals.Ground

/-- **`JointRepresentative`: joint representatives of `L²(Phys; L²(Phys; B))`.** -/
theorem jointRepresentative_uncurry_holds : jointRepresentative_uncurry_statement := by
  intro B _ _ _ _ q
  obtain ⟨v, hv, hm, h⟩ :=
    JointRepresentative.uncurry_exists (μ := (volume : Measure Phys)) (ν := (volume : Measure Phys)) q
  exact ⟨v, hv, hm, h⟩

end ThermalCrystals.Ground
