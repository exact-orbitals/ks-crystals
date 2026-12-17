import ThermalCrystals.Ground.GenericMultiplierTests

/-! # Bounded localization, Hardy absorption and field moments -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal ContDiff
namespace ThermalCrystals.Ground.ColumnEngine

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
def FieldTest.budget {Ω : Type*} [MeasurableSpace Ω] (t : FieldTest) (M S : Ω → ℝ) (μ : Measure Ω) : ℝ≥0∞ :=
  ∫⁻ w, ENNReal.ofReal (S w) * factorBudget t.p (Real.log (fieldBracket (M w))) *
    factorBudget t.q (Real.log (S w)) ∂μ

/-- Real terms in the weak equation tested with a bounded real localization. The form
term is the squared norm of the localized section in the integrated form space. -/
structure LocalizedFieldEnergy where
  kinetic : ℝ≥0
  mass : ℝ≥0
  ims : ℝ≥0
  pole : ℝ

/-- Weak form data for bounded tests only. `Q` is the integrated local form space; its
vectors for the two localizers represent `JχpqF` and `Jχ(M/⟨M⟩)pqF`. The pairing is
with a field form bounded on `Q`, and no field moments occur among the hypotheses.
The two pole/IMS estimates are the scalar terms in the ordinary tested weak equation. -/
structure FieldFormData {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : ι → ℕ → Measure Ω) (M S : ι → Ω → ℝ) (depth : ℕ) where
  Q : ι → Type*
  [groupQ : ∀ i, NormedAddCommGroup (Q i)]
  [hilbertQ : ∀ i, InnerProductSpace ℂ (Q i)]
  [completeQ : ∀ i, CompleteSpace (Q i)]
  vector : ∀ i, ℕ → FieldTest → Bool → Q i
  form : ∀ i, Q i →L⋆[ℂ] Q i →L[ℂ] ℂ
  terms : ι → ℕ → FieldTest → Bool → LocalizedFieldEnergy
  fieldBound : ℝ≥0
  poleBound : ℝ≥0
  shift : ℝ≥0
  budgetBound : ℝ≥0
  form_le : ∀ i ξ η, |(form i ξ η).re| ≤ (fieldBound:ℝ)*‖ξ‖*‖η‖
  field_pair : ∀ i j, j < depth → ∀ t,
    t.pair (M i) (S i) (μ i j) = ENNReal.ofReal ((form i (vector i j t false) (vector i j t true)).re)
  weak : ∀ i j, j < depth → ∀ t ε, let e := terms i j t ε
    ‖vector i j t ε‖^2 + e.kinetic / 2 ≤ (e.ims:ℝ) + e.pole + shift*e.mass
  hardy : ∀ i j, j < depth → ∀ t ε, let e := terms i j t ε
    e.pole ≤ (poleBound:ℝ)*Real.sqrt e.kinetic*Real.sqrt e.mass
  cutoff_cost : ∀ i j, j < depth → ∀ t ε, let e := terms i j t ε
    (e.ims+e.mass : ℝ≥0) ≤ (budgetBound:ℝ≥0∞)*t.budget (M i) (S i) (μ i (j+1))

attribute [instance] FieldFormData.groupQ FieldFormData.hilbertQ FieldFormData.completeQ

end ThermalCrystals.Ground.ColumnEngine
