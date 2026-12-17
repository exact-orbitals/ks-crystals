import ThermalCrystals.BoxSineTensor
import ThermalCrystals.BoxSlaterMarginal

/-! The two orthogonal spin rows used by the fixed-box Slater trial. -/
open MeasureTheory
noncomputable section
namespace ThermalCrystals

/-- Put a real spatial orbital into one of the two spin rows. -/
def boxSpinRow {P : Type*} (s : Bool) (f : P → ℝ) (z : P × Bool) : ℝ :=
  f z.1 * if z.2 = s then 1 else 0

theorem boxSpinRow_measurable {P : Type*} [MeasurableSpace P]
    (s : Bool) {f : P → ℝ} (hf : Measurable f) : Measurable (boxSpinRow s f) := by
  unfold boxSpinRow
  apply Measurable.mul (hf.comp measurable_fst)
  exact Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
    measurable_const measurable_const

/-- Spatial L² membership passes to either spin row with counting spin measure. -/
theorem boxSpinRow_memLp {P : Type*} [MeasurableSpace P] (μ : Measure P) [SigmaFinite μ]
    (s : Bool) {f : P → ℝ} (hf : MemLp f 2 μ) (hm : Measurable f) :
    MemLp (boxSpinRow s f) 2 (μ.prod (Measure.count : Measure Bool)) := by
  apply (memLp_two_iff_integrable_sq (boxSpinRow_measurable s hm).aestronglyMeasurable).2
  have he : (fun z => boxSpinRow s f z ^ 2) =
      fun z : P × Bool => f z.1 ^ 2 * (if z.2 = s then (1 : ℝ) else 0) := by
    ext z
    by_cases h : z.2 = s <;> simp [boxSpinRow, h]
  rw [he]
  exact Integrable.mul_prod hf.integrable_sq
    (Integrable.of_finite (μ := (Measure.count : Measure Bool))
      (f := fun b : Bool => if b = s then (1 : ℝ) else 0))

/-- Equal spin rows preserve the spatial inner product; opposite rows are
exactly orthogonal, without any spatial disjointness requirement. -/
theorem boxSpinRow_inner {P : Type*} [MeasurableSpace P] (μ : Measure P) [SigmaFinite μ]
    (s t : Bool) (f g : P → ℝ)
    (_hfg : Integrable (fun x => f x * g x) μ) :
    (∫ z : P × Bool, boxSpinRow s f z * boxSpinRow t g z ∂μ.prod Measure.count) =
      if s = t then (∫ x, f x * g x ∂μ) else 0 := by
  have he : (fun z => boxSpinRow s f z * boxSpinRow t g z) =
      fun z : P × Bool => (f z.1 * g z.1) *
        ((if z.2 = s then (1 : ℝ) else 0) * (if z.2 = t then 1 else 0)) := by
    ext z
    unfold boxSpinRow
    ring
  rw [he, integral_prod_mul (fun x : P => f x * g x)
    (fun b : Bool => (if b = s then (1 : ℝ) else 0) * (if b = t then 1 else 0))]
  cases s <;> cases t <;> simp [integral_fintype]

end ThermalCrystals
