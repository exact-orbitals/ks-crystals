import ThermalCrystals.Ground.TwoHoleLeafStatements

/-! # Shell rates: the physical shell -/

noncomputable section

namespace ThermalCrystals.Ground.ShellRates

/-- The physical shell `t/2 ≤ ‖X‖ ≤ 2t`. -/
def shellS (n : ℕ) (t : ℝ) : Set (EuclideanSpace ℝ (Fin n)) := {X | t / 2 ≤ ‖X‖ ∧ ‖X‖ ≤ 2 * t}

end ThermalCrystals.Ground.ShellRates
