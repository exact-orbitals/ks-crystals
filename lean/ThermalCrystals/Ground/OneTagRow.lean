module

public import ThermalCrystals.Ground.OneHoleShiftedExteriorForm
public import ThermalCrystals.Ground.AngularOneTag
public import ThermalCrystals.Ground.ConormalInteriorStep
public import ThermalCrystals.Ground.TwoHoleMultiplierIMS

/-! The smooth-masked tagged column satisfies the tested one-tag chart equation on the realized
shifted exterior form. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground

open ColumnRegularity SmoothMultiplier

local notation "μ" => (volume : Measure Phys)

/-- The one-tag chart data and tested equation for one spectator mask, with uniform scalar
parameters and form bounds. -/
structure OneTagRow {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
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
