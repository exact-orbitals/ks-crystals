import ThermalCrystals.Ground.GenericMultiplierPhysicalBudget
import ThermalCrystals.Ground.GenericProductEnergyEquation

/-! # Physical realizations of the positive field-moment bootstrap -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace ThermalCrystals.Ground.ColumnEngine

/-- The realized form space embeds into the physical configuration Hilbert space.
A separate scalar multiplication representation can be supplied for each observation
and volume. The physical mask, both truncated columns and their full coordinate
cost appear explicitly. -/
structure PhysicalFieldForms {Ω ι H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (μ : ι → Measure Ω) (F : ι → Ω → H) (mask : ι → ℕ → Ω → ℝ)
    (M S : ι → Ω → ℝ) (depth : ℕ) where
  Q : ι → Type*
  [groupQ : ∀ i, NormedAddCommGroup (Q i)]
  [hilbertQ : ∀ i, InnerProductSpace ℂ (Q i)]
  [completeQ : ∀ i, CompleteSpace (Q i)]
  embed : ∀ i, Q i →L[ℂ] Lp H 2 (μ i)
  vector : ∀ i, ℕ → FieldTest → Bool → Q i
  form : ∀ i, Q i →L⋆[ℂ] Q i →L[ℂ] ℂ
  n : ι → ℕ
  (A D fieldBound poleBound shift : ℝ≥0)
  slices : ∀ i j, j < depth → ∀ x,
    PaddedFieldSlices (Fin (n i)) (M i x) (S i x) (mask i j x) (mask i (j+1) x) A D
  mask_mem : ∀ i j, j ≤ depth → MemLp (fun x => mask i j x • F i x) 2 (μ i)
  field_measurable : ∀ i, Measurable (M i)
  count_measurable : ∀ i, Measurable (S i)
  represents : ∀ i j, j < depth → ∀ t b, ∀ᵐ x ∂μ i,
    embed i (vector i j t b) x = t.value b (M i x) (S i x) • (mask i j x • F i x)
  action : ∀ i j, j < depth → ∀ t, (form i (vector i j t false) (vector i j t true)).re =
    ∫ x, (inner ℂ (embed i (vector i j t false) x) (M i x • embed i (vector i j t true) x)).re ∂μ i
  form_norm : ∀ i, ‖form i‖ ≤ fieldBound
  terms : ι → ℕ → FieldTest → Bool → LocalizedFieldEnergy
  tested : ∀ i j, j < depth → ∀ t b, let e := terms i j t b
    ‖vector i j t b‖^2+e.kinetic/2 ≤ (e.ims:ℝ)+e.pole+shift*e.mass
  pole : ∀ i j, j < depth → ∀ t b, let e := terms i j t b
    e.pole ≤ (poleBound:ℝ)*Real.sqrt e.kinetic*Real.sqrt e.mass
  cost : ∀ i j (hj : j < depth) t b, let e := terms i j t b
    ((e.ims+e.mass : ℝ≥0):ℝ≥0∞) =
      ∫⁻ x, ENNReal.ofReal ((slices i j hj x).cost t b*‖F i x‖^2) ∂μ i

attribute [instance] PhysicalFieldForms.groupQ PhysicalFieldForms.hilbertQ PhysicalFieldForms.completeQ

end ThermalCrystals.Ground.ColumnEngine
