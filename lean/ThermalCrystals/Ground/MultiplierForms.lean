module

public import ThermalCrystals.Ground.MultiplierTests

/-! # Bounded localization, Hardy absorption and field moments -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal ContDiff
namespace ThermalCrystals.Ground.ColumnRegularity

/-- Bounded compact scalar factors used on the logarithmic field and count coordinates. -/
structure FieldTest where
  p : ℝ → ℝ
  q : ℝ → ℝ
  p_smooth : ContDiff ℝ ∞ p
  p_compact : HasCompactSupport p
  q_smooth : ContDiff ℝ ∞ q
  q_compact : HasCompactSupport q

/-- The product of the two signed field tests, paired with `M`. -/
def FieldTest.pair {Ω : Type*} [MeasurableSpace Ω] (t : FieldTest) (M S : Ω → ℝ) (μ : Measure Ω) : ℝ≥0∞ :=
  ∫⁻ w, ENNReal.ofReal ((M w)^2/fieldBracket (M w)) *
    ENNReal.ofReal ((t.p (Real.log (fieldBracket (M w))))^2) *
    ENNReal.ofReal ((t.q (Real.log (S w)))^2) ∂μ

/-- A common envelope for the two localization costs on the padded chart. -/
def FieldTest.totalBound {Ω : Type*} [MeasurableSpace Ω] (t : FieldTest) (M S : Ω → ℝ) (μ : Measure Ω) : ℝ≥0∞ :=
  ∫⁻ w, ENNReal.ofReal (S w) * factorEnvelope t.p (Real.log (fieldBracket (M w))) *
    factorEnvelope t.q (Real.log (S w)) ∂μ

end ThermalCrystals.Ground.ColumnRegularity
