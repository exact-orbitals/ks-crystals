import ThermalCrystals.GridH1Translation

/-!
# Elementary Fourier Sobolev composition estimates

The estimates follow from the proved translation criterion. In particular the
positive square-root operation is proved here, rather than made a feasibility input.
-/

open MeasureTheory Filter Topology Complex
open scoped ENNReal InnerProductSpace ComplexConjugate

noncomputable section

namespace ThermalCrystals.GridMinimizer

theorem real_cast_sub_norm_sq (x y : ℝ) : ‖(x : ℂ) - (y : ℂ)‖ ^ 2 = (x - y) ^ 2 := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Pointwise domination of squared differences transfers H¹, with the corresponding
quantitative bound on every reduced Fourier derivative. -/
theorem memH1_of_dominated_differences {f g : Cell → ℂ} (hf : MemH1 f)
    (hg : MemLp g 2 μcell) {A : ℝ} (hA : 0 ≤ A)
    (hdom : ∀ x y, ‖g x - g y‖ ^ 2 ≤ A * ‖f x - f y‖ ^ 2) :
    MemH1 g ∧ ∀ a, (∑' n : Fin 3 → ℤ, (n a : ℝ) ^ 2 * ‖coeff g n‖ ^ 2) ≤
      A * (∑' n : Fin 3 → ℤ, (n a : ℝ) ^ 2 * ‖coeff f n‖ ^ 2) := by
  apply memH1_of_axis_bounds hg
    (fun a => A * ∑' n : Fin 3 → ℤ, (n a : ℝ) ^ 2 * ‖coeff f n‖ ^ 2)
    (fun a => mul_nonneg hA (tsum_nonneg fun n => by positivity))
  intro a t _
  have hfi := ((cellTranslate_memLp hf.1 (axisShift a t)).sub hf.1).norm.integrable_sq
  have hgi := ((cellTranslate_memLp hg (axisShift a t)).sub hg).norm.integrable_sq
  calc
    _ ≤ ∫ θ, A * ‖cellTranslate (axisShift a t) f θ - f θ‖ ^ 2 ∂μcell :=
      integral_mono hgi (hfi.const_mul A) (fun θ => hdom (axisShift a t + θ) θ)
    _ = A * ∫ θ, ‖cellTranslate (axisShift a t) f θ - f θ‖ ^ 2 ∂μcell := integral_const_mul _ _
    _ ≤ A * ((2 * Real.pi * t) ^ 2 *
        (∑' n : Fin 3 → ℤ, (n a : ℝ) ^ 2 * ‖coeff f n‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (axis_difference_bound hf a t) hA
    _ = _ := by ring

theorem sqrt_difference_sq_le {m x y : ℝ} (hm : 0 < m) (hx : m ≤ x) (hy : m ≤ y) :
    (Real.sqrt x - Real.sqrt y) ^ 2 ≤ (4 * m)⁻¹ * (x - y) ^ 2 := by
  have hx0 : 0 ≤ x := hm.le.trans hx
  have hy0 : 0 ≤ y := hm.le.trans hy
  have hxm := Real.sqrt_le_sqrt hx
  have hym := Real.sqrt_le_sqrt hy
  have hsx := Real.sq_sqrt hx0
  have hsy := Real.sq_sqrt hy0
  have hsm := Real.sq_sqrt hm.le
  have hsum : 4 * m ≤ (Real.sqrt x + Real.sqrt y) ^ 2 := by
    nlinarith [Real.sqrt_nonneg x, Real.sqrt_nonneg y, Real.sqrt_nonneg m]
  have heq : (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y) = x - y := by
    nlinarith
  have heq2 : (Real.sqrt x - Real.sqrt y) ^ 2 * (Real.sqrt x + Real.sqrt y) ^ 2 =
      (x - y) ^ 2 := by rw [← mul_pow, heq]
  have hmul := mul_le_mul_of_nonneg_left hsum (sq_nonneg (Real.sqrt x - Real.sqrt y))
  have hbound : (Real.sqrt x - Real.sqrt y) ^ 2 ≤ (x - y) ^ 2 / (4 * m) := by
    apply (le_div_iff₀ (by positivity : 0 < 4 * m)).mpr
    nlinarith
  simpa only [div_eq_mul_inv, mul_comm] using hbound

theorem sqrt_difference_norm_sq_le {m x y : ℝ} (hm : 0 < m) (hx : m ≤ x) (hy : m ≤ y) :
    ‖(Real.sqrt x : ℂ) - (Real.sqrt y : ℂ)‖ ^ 2 ≤
      (4 * m)⁻¹ * ‖(x : ℂ) - (y : ℂ)‖ ^ 2 := by
  rw [real_cast_sub_norm_sq, real_cast_sub_norm_sq]
  exact sqrt_difference_sq_le hm hx hy

theorem sqrt_profile_memLp {σ : Cell → ℝ} (hσm : AEStronglyMeasurable σ μcell)
    {M : ℝ} (hM : ∀ θ, σ θ ≤ M) : MemLp (fun θ => (Real.sqrt (σ θ) : ℂ)) 2 μcell := by
  simpa only [mul_one] using root_mul_memLp hσm hM
    (show MemLp (fun _ : Cell => (1 : ℂ)) 2 μcell from memLp_const 1)

/-- A bounded real H¹ profile with a positive floor has an H¹ square root, with an
explicit derivative bound depending only on that floor. -/
theorem sqrt_memH1 {σ : Cell → ℝ} (hσ : MemH1 (fun θ => (σ θ : ℂ)))
    (hσm : AEStronglyMeasurable σ μcell) {m M : ℝ} (hm : 0 < m)
    (hlo : ∀ θ, m ≤ σ θ) (hM : ∀ θ, σ θ ≤ M) :
    MemH1 (fun θ => (Real.sqrt (σ θ) : ℂ)) ∧
      ∀ a, (∑' n : Fin 3 → ℤ, (n a : ℝ) ^ 2 *
        ‖coeff (fun θ => (Real.sqrt (σ θ) : ℂ)) n‖ ^ 2) ≤
        (4 * m)⁻¹ * (∑' n : Fin 3 → ℤ, (n a : ℝ) ^ 2 *
          ‖coeff (fun θ => (σ θ : ℂ)) n‖ ^ 2) := by
  exact memH1_of_dominated_differences
    (f := fun θ => (σ θ : ℂ)) (g := fun θ => (Real.sqrt (σ θ) : ℂ))
    hσ (sqrt_profile_memLp hσm hM) (A := (4 * m)⁻¹) (by positivity)
    (fun x y => sqrt_difference_norm_sq_le hm (hlo x) (hlo y))


end ThermalCrystals.GridMinimizer
