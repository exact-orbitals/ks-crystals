module

public import Mathlib

/-!
# The quartic term in the energy of a normalized family

Bounds for a family of unit vectors `u`: `a = |Du|²`, `g = |∇√(1 + a)|²`, `h = |D²u|²` and `t =
|Δ_D u|²` are functions on a probability space with `∫ h = ∫ t`.
-/

open MeasureTheory
@[expose] public noncomputable section
namespace ThermalCrystals.Ground

private theorem quartic_absorb {a e w r s E : ℝ} (ha : 0 ≤ a) (hw : e ^ 2 ≤ w) :
    8 * w + 8 * (r * a) + (2 * e - a + s - r + 2 * E) * (1 + a) + a ^ 2 - a ^ 2 / 3 ≤
      -(a ^ 2 / 6) + 400 * (1 + E ^ 2) * (1 + w + r ^ 2 + s ^ 2) := by
  have h1 : (7 * r + 2 * e + s + 2 * E) * a ≤
      a ^ 2 / 6 + 6 * (49 * r ^ 2 + 4 * e ^ 2 + s ^ 2 + 4 * E ^ 2) := by
    nlinarith [sq_nonneg (a - 3 * (7 * r + 2 * e + s + 2 * E)), sq_nonneg (7 * r - 2 * e),
      sq_nonneg (7 * r - s), sq_nonneg (7 * r - 2 * E), sq_nonneg (2 * e - s),
      sq_nonneg (2 * e - 2 * E), sq_nonneg (s - 2 * E)]
  have h2 : 2 * e + s - r + 2 * E ≤ 4 + e ^ 2 + s ^ 2 + r ^ 2 + E ^ 2 := by
    nlinarith [sq_nonneg (e - 1), sq_nonneg (s - 1 / 2), sq_nonneg (r + 1 / 2), sq_nonneg (E - 1)]
  have h3 : 0 ≤ E ^ 2 * w := mul_nonneg (sq_nonneg _) ((sq_nonneg _).trans hw)
  have h4 : 0 ≤ E ^ 2 * r ^ 2 := by positivity
  have h5 : 0 ≤ E ^ 2 * s ^ 2 := by positivity
  nlinarith [sq_nonneg r, sq_nonneg s, sq_nonneg E, sq_nonneg e]

/-- Uniform bounds for `∫ |Du|⁴` and `∫ |∇√(1 + |Du|²)|²`. -/
theorem normalized_energy {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {a g h t e w r s v : X → ℝ} {E : ℝ} (ia : Integrable a μ) (ia2 : Integrable (fun x => a x ^ 2) μ)
    (ig : Integrable g μ) (ih : Integrable h μ) (it : Integrable t μ) (iw : Integrable w μ)
    (ir : Integrable (fun x => r x ^ 2) μ) (is : Integrable (fun x => s x ^ 2) μ)
    (iv : Integrable (fun x => v x * (1 + a x)) μ)
    (h₀ : ∀ᵐ x ∂μ, 0 ≤ a x) (hw : ∀ᵐ x ∂μ, e x ^ 2 ≤ w x)
    (hv : ∀ᵐ x ∂μ, 2 * v x = 2 * e x - a x + s x - r x)
    (ht : ∀ᵐ x ∂μ, t x ≤ a x ^ 2 + 8 * w x + 8 * (r x * a x))
    (hh : ∀ᵐ x ∂μ, g x + a x ^ 2 / 3 ≤ h x) (hi : ∫ x, h x ∂μ = ∫ x, t x ∂μ)
    (hE : -E * ∫ x, (1 + a x) ∂μ ≤ 1 / 2 * ∫ x, g x ∂μ + ∫ x, v x * (1 + a x) ∂μ) :
    ∫ x, a x ^ 2 ∂μ ≤ 2400 * (1 + E ^ 2) * ∫ x, (1 + w x + r x ^ 2 + s x ^ 2) ∂μ ∧
    ∫ x, g x ∂μ ≤ 12100 * (1 + E ^ 2) * ∫ x, (1 + w x + r x ^ 2 + s x ^ 2) ∂μ := by
  have iB : Integrable (fun x => 1 + w x + r x ^ 2 + s x ^ 2) μ :=
    (((integrable_const 1).add iw).add ir).add is
  have i1 : Integrable (fun x => 1 + a x) μ := (integrable_const 1).add ia
  have i2 : Integrable (fun x => g x + t x) μ := ig.add it
  have i3 : Integrable (fun x => g x + t x - h x) μ := i2.sub ih
  have i4 : Integrable (fun x => g x + t x - h x + 2 * (v x * (1 + a x))) μ :=
    i3.add (iv.const_mul 2)
  have h1 : ∫ x, (g x + t x - h x + 2 * (v x * (1 + a x)) + 2 * E * (1 + a x)) ∂μ ≤
      ∫ x, (-(1 / 6) * a x ^ 2 + 400 * (1 + E ^ 2) * (1 + w x + r x ^ 2 + s x ^ 2)) ∂μ := by
    refine integral_mono_ae (i4.add (i1.const_mul _))
      ((ia2.const_mul _).add (iB.const_mul _)) ?_
    filter_upwards [h₀, hw, hv, ht, hh] with x x0 xw xv xt xh
    have := quartic_absorb (E := E) (r := r x) (s := s x) x0 xw
    have e1 : 2 * (v x * (1 + a x)) = (2 * e x - a x + s x - r x) * (1 + a x) := by
      rw [← mul_assoc, xv]
    rw [e1]
    linarith
  rw [integral_add i4 (i1.const_mul _), integral_add i3 (iv.const_mul 2), integral_sub i2 ih,
    integral_add ig it, integral_add (ia2.const_mul _) (iB.const_mul _)] at h1
  simp only [integral_const_mul] at h1
  have i5 : Integrable (fun x => t x - 1 / 3 * a x ^ 2) μ := it.sub (ia2.const_mul _)
  have i6 : Integrable (fun x => t x - h x) μ := it.sub ih
  have h2 : ∫ x, g x ∂μ ≤ ∫ x, (t x - 1 / 3 * a x ^ 2) ∂μ - ∫ x, (t x - h x) ∂μ := by
    rw [← integral_sub i5 i6]
    refine integral_mono_ae ig (i5.sub i6) ?_
    filter_upwards [hh] with x xh
    linarith
  have h3 : ∫ x, (t x - 1 / 3 * a x ^ 2) ∂μ ≤
      ∫ x, (5 * a x ^ 2 + 8 * (1 + w x + r x ^ 2 + s x ^ 2)) ∂μ := by
    refine integral_mono_ae i5 ((ia2.const_mul _).add (iB.const_mul _)) ?_
    filter_upwards [ht] with x xt
    nlinarith [sq_nonneg (r x - a x), sq_nonneg (s x), sq_nonneg (r x), sq_nonneg (a x)]
  rw [integral_sub it ih, hi, sub_self, sub_zero] at h2
  rw [integral_add (ia2.const_mul _) (iB.const_mul _)] at h3
  simp only [integral_const_mul] at h3
  have hB : 0 ≤ ∫ x, (1 + w x + r x ^ 2 + s x ^ 2) ∂μ := by
    refine integral_nonneg_of_ae (hw.mono fun x xw => ?_)
    have := (sq_nonneg _).trans xw
    dsimp only [Pi.zero_apply]
    positivity
  have hE' : 0 ≤ E ^ 2 * ∫ x, (1 + w x + r x ^ 2 + s x ^ 2) ∂μ := by positivity
  constructor <;> linarith

end ThermalCrystals.Ground
