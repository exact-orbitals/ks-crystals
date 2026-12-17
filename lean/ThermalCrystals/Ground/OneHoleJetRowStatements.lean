import ThermalCrystals.Ground.OneHoleTraceFormStatements
import ThermalCrystals.Ground.GenericAngularOneTag
import ThermalCrystals.Ground.GenericConormalInteriorStep
import ThermalCrystals.Ground.TwoHoleMultiplierIMS

/-! # The one-hole physical row on the one-tag chart

The tagged chart column behind the one-hole smooth mask satisfies the original tested
row of the angular energy engine (`ColumnEngine.angular_energy_of_row`) and of the
conormal interior step (`ColumnEngine.ConormalInteriorStep.Row`) on the one-tag chart of
the realized shifted exterior form.

The chart embedding is `√2` times the realization evaluation. The frozen form is twice
the realized inner product and the spectator increment is twice the regular potential
increment, so that the coercivity field of the chart form holds with unit coefficient
on a small chart. The scalar `κ` restores the realization shift.
-/

noncomputable section

open MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground

open ColumnEngine GateKinetic

local notation "μ" => (volume : Measure Phys)

/-- Chart data and tested row for one spectator mask on a one-tag chart. All
fixed-system fields can depend on the system; the parameters `Z κ σ C₁ C₂` are the
engine constants. -/
structure OneTagPhysicalRow {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    [CompleteSpace Q] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : AngularChartDomain Q Q H 0) (k : ℕ) {U : Set Phys} (openU : IsOpen U)
    (Z κ σ C₁ C₂ : ℝ) (u : Lp Q 2 μ) where
  J : G.Mask
  vel : J.Velocity
  m : ℕ
  A : J.ChartForm U k m σ C₁ C₂
  F₀ : ConormalChartForm Q U
  same : ∀ x ∈ U, F₀.val x = A.full x
  cost : ∀ i, ∃ c : ℝ, 0 ≤ c ∧ ∀ f, ‖A.derivative i f‖ ≤ c * ‖G.embed f‖
  row : ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U → ∀ f,
    tagFormRow G.kinetic Z (F₀.addConstant openU
      (angularTransverseForm G.kinetic G.dy vel.derivative 0 κ)).val u φ (J.full (J.full f)) = 0

end ThermalCrystals.Ground
