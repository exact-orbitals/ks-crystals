import ThermalCrystals.GridH1Calculus

open MeasureTheory Filter Topology Complex
open scoped ENNReal InnerProductSpace ComplexConjugate
noncomputable section
namespace ThermalCrystals.GridMinimizer

/-- The bounded H¹ algebra estimate, proved by the same L² translation criterion. -/
theorem product_memH1 {f g : Cell → ℂ} (hf : MemH1 f) (hg : MemH1 g)
    {Mf Mg : ℝ}
    (hfb : ∀ θ, ‖f θ‖ ≤ Mf) (hgb : ∀ θ, ‖g θ‖ ≤ Mg) :
    MemH1 (fun θ => f θ * g θ) ∧
      ∀ a, (∑' n : Fin 3 → ℤ, (n a : ℝ) ^ 2 * ‖coeff (fun θ => f θ * g θ) n‖ ^ 2) ≤
        2 * Mf ^ 2 * (∑' n : Fin 3 → ℤ, (n a : ℝ) ^ 2 * ‖coeff g n‖ ^ 2) +
        2 * Mg ^ 2 * (∑' n : Fin 3 → ℤ, (n a : ℝ) ^ 2 * ‖coeff f n‖ ^ 2) := by
  have hfg : MemLp (fun θ => f θ * g θ) 2 μcell :=
    (hg.1.norm.const_mul Mf).mono'
      (hf.1.aestronglyMeasurable.mul hg.1.aestronglyMeasurable)
      (Eventually.of_forall fun θ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hfb θ) (norm_nonneg _))
  have hdiff (x y : Cell) : ‖f x * g x - f y * g y‖ ^ 2 ≤
      2 * Mf ^ 2 * ‖g x - g y‖ ^ 2 + 2 * Mg ^ 2 * ‖f x - f y‖ ^ 2 := by
    have heq : f x * g x - f y * g y = f x * (g x - g y) + g y * (f x - f y) := by ring
    have hn : ‖f x * g x - f y * g y‖ ≤ Mf * ‖g x - g y‖ + Mg * ‖f x - f y‖ := by
      rw [heq]
      apply (norm_add_le _ _).trans
      rw [norm_mul, norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (hfb x) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (hgb y) (norm_nonneg _))
    calc
      _ ≤ (Mf * ‖g x - g y‖ + Mg * ‖f x - f y‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hn 2
      _ ≤ 2 * ((Mf * ‖g x - g y‖) ^ 2 + (Mg * ‖f x - f y‖) ^ 2) := add_sq_le
      _ = _ := by ring
  apply memH1_of_axis_bounds hfg
    (fun a => 2 * Mf ^ 2 * (∑' n : Fin 3 → ℤ, (n a : ℝ) ^ 2 * ‖coeff g n‖ ^ 2) +
      2 * Mg ^ 2 * (∑' n : Fin 3 → ℤ, (n a : ℝ) ^ 2 * ‖coeff f n‖ ^ 2))
    (fun a => by
      apply add_nonneg <;> apply mul_nonneg (by positivity) <;>
        exact tsum_nonneg fun n => by positivity)
  intro a t _
  have hfi : Integrable (fun θ => ‖f (axisShift a t + θ) - f θ‖ ^ 2) μcell :=
    ((cellTranslate_memLp hf.1 (axisShift a t)).sub hf.1).norm.integrable_sq
  have hgi : Integrable (fun θ => ‖g (axisShift a t + θ) - g θ‖ ^ 2) μcell :=
    ((cellTranslate_memLp hg.1 (axisShift a t)).sub hg.1).norm.integrable_sq
  have hpgi : Integrable (fun θ =>
      ‖(f (axisShift a t + θ) * g (axisShift a t + θ)) - f θ * g θ‖ ^ 2) μcell :=
    ((cellTranslate_memLp hfg (axisShift a t)).sub hfg).norm.integrable_sq
  have hr1 : Integrable (fun θ => 2 * Mf ^ 2 * ‖g (axisShift a t + θ) - g θ‖ ^ 2) μcell :=
    hgi.const_mul (2 * Mf ^ 2)
  have hr2 : Integrable (fun θ => 2 * Mg ^ 2 * ‖f (axisShift a t + θ) - f θ‖ ^ 2) μcell :=
    hfi.const_mul (2 * Mg ^ 2)
  have hrs : Integrable (fun θ => 2 * Mf ^ 2 * ‖g (axisShift a t + θ) - g θ‖ ^ 2 +
      2 * Mg ^ 2 * ‖f (axisShift a t + θ) - f θ‖ ^ 2) μcell := hr1.add hr2
  have hdom (θ : Cell) : ‖f (axisShift a t + θ) * g (axisShift a t + θ) - f θ * g θ‖ ^ 2 ≤
      2 * Mf ^ 2 * ‖g (axisShift a t + θ) - g θ‖ ^ 2 +
      2 * Mg ^ 2 * ‖f (axisShift a t + θ) - f θ‖ ^ 2 := hdiff (axisShift a t + θ) θ
  have htest := integral_mono hpgi hrs hdom
  calc
    _ ≤ ∫ θ, 2 * Mf ^ 2 * ‖g (axisShift a t + θ) - g θ‖ ^ 2 +
        2 * Mg ^ 2 * ‖f (axisShift a t + θ) - f θ‖ ^ 2 ∂μcell :=
      htest
    _ = 2 * Mf ^ 2 * (∫ θ, ‖g (axisShift a t + θ) - g θ‖ ^ 2 ∂μcell) +
        2 * Mg ^ 2 * (∫ θ, ‖f (axisShift a t + θ) - f θ‖ ^ 2 ∂μcell) := by
      rw [integral_add (hgi.const_mul (2 * Mf ^ 2)) (hfi.const_mul (2 * Mg ^ 2)),
        integral_const_mul, integral_const_mul]
    _ ≤ 2 * Mf ^ 2 * ((2 * Real.pi * t) ^ 2 *
        (∑' n : Fin 3 → ℤ, (n a : ℝ) ^ 2 * ‖coeff g n‖ ^ 2)) +
        2 * Mg ^ 2 * ((2 * Real.pi * t) ^ 2 *
        (∑' n : Fin 3 → ℤ, (n a : ℝ) ^ 2 * ‖coeff f n‖ ^ 2)) :=
      add_le_add (mul_le_mul_of_nonneg_left (by simpa only [cellTranslate] using axis_difference_bound hg a t) (by positivity))
        (mul_le_mul_of_nonneg_left (by simpa only [cellTranslate] using axis_difference_bound hf a t) (by positivity))
    _ = _ := by ring

end ThermalCrystals.GridMinimizer
