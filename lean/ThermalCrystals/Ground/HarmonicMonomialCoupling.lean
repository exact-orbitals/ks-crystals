module

public import ThermalCrystals.Ground.CoordinateMonomials
public import ThermalCrystals.Ground.TaylorProjection
public import ThermalCrystals.Ground.AngularTaylorSelection

/-!
# The integral of a monomial against two spherical harmonics

The integral `∫ Y_{d,a'} x^ι Y_{e,i}` over the sphere vanishes unless `j + e ≥ d` and `j + e − d`
is even, where `j` is the degree of the monomial `x^ι`.
-/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped Nat InnerProductSpace
namespace ThermalCrystals.Ground

/-- The integral `∫ Y_{d,a'} x^ι Y_{e,i}` of a monomial against two spherical harmonics. -/
def harmonicMonomialCoupling (d : ℕ) (a' : Fin (2 * d + 1)) {j : ℕ} (ι : Fin j → Fin 3) (e : ℕ)
    (i : Fin (2 * e + 1)) : ℝ :=
  ∫ ω, Yk ⟨d, a'⟩ ω * peval (ColumnRegularity.angularJetMonomial ι) ω * Yk ⟨e, i⟩ ω ∂sphMeasure

/-- The integral of a monomial against two spherical harmonics vanishes unless the degrees satisfy
the triangle inequality and have an even sum. -/
theorem harmonicMonomialCoupling_eq_zero {d : ℕ}
    (a' : Fin (2 * d + 1)) {j : ℕ} (ι : Fin j → Fin 3) {e : ℕ} (i : Fin (2 * e + 1))
    (h : j + e < d ∨ j + d < e ∨ Odd (j + d + e)) : harmonicMonomialCoupling d a' ι e i = 0 :=
  taylorProjection_selection j (ColumnRegularity.angularJetMonomial ι) (ColumnRegularity.angularJetMonomial_homogeneous ι) d a' e i h

/-- The powers of the radius in one term of the expansion. -/
theorem harmonicMonomial_power_eq {r : ℝ} (hr : 0 < r) {d j e : ℕ} (h : d ≤ j + e) :
    r⁻¹ ^ d * r ^ j = r ^ (j + e - d) * r⁻¹ ^ e := by
  have hr0 : r ≠ 0 := hr.ne'
  have e1 : j + e = (j + e - d) + d := by omega
  have h2 : r ^ (j + e - d) * r⁻¹ ^ e * r ^ e * r ^ d = r ^ j * r ^ e := by
    rw [mul_assoc (r ^ (j + e - d)), ← mul_pow, inv_mul_cancel₀ hr0, one_pow, mul_one, ← pow_add,
      ← e1, pow_add]
  have h3 : r⁻¹ ^ d * r ^ j * r ^ e * r ^ d = r ^ j * r ^ e := by
    have : r⁻¹ ^ d * r ^ d = 1 := by rw [← mul_pow, inv_mul_cancel₀ hr0, one_pow]
    calc r⁻¹ ^ d * r ^ j * r ^ e * r ^ d = (r⁻¹ ^ d * r ^ d) * (r ^ j * r ^ e) := by ring
      _ = r ^ j * r ^ e := by rw [this, one_mul]
  have hne : r ^ e * r ^ d ≠ 0 := by positivity
  have := h3.trans h2.symm
  rw [mul_assoc, mul_assoc (r ^ (j + e - d) * r⁻¹ ^ e)] at this
  exact mul_right_cancel₀ hne this

end ThermalCrystals.Ground
