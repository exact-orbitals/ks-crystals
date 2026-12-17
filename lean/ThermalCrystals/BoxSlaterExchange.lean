import ThermalCrystals.BoxSlaterPair
import ThermalCrystals.BoxSpinTrial

/-! Nonpositive exchange for the actual Slater pair density and passage to
nonnegative measurable kernels by monotone bounded truncation. -/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ThermalCrystals

/-- The real-orbital direct-minus-exchange density. Its identification with the
actual determinant pair marginal is `boxSlater_pair_density_identity`. -/
def boxPairDensity {A : Type*} {n : ℕ} (u : Fin n → A → ℝ) (x y : A) : ℝ :=
  (∑ i, u i x ^ 2) * (∑ i, u i y ^ 2) - (∑ i, u i x * u i y) ^ 2

theorem boxPairDensity_le_direct {A : Type*} {n : ℕ} (u : Fin n → A → ℝ) (x y : A) :
    boxPairDensity u x y ≤ (∑ i, u i x ^ 2) * (∑ i, u i y ^ 2) := by
  exact sub_le_self _ (sq_nonneg _)

/-- Direct domination for nonnegative kernels, in the extended nonnegative
integral. This includes singular kernels and states no finiteness without a
finite direct term. Symmetry and boundedness are unnecessary for domination. -/
theorem box_exchange_kernel_bound {A : Type*} [MeasurableSpace A] (μ : Measure A)
    {n : ℕ} (u : Fin n → A → ℝ) (_hu : ∀ i, Measurable (u i))
    (W : A × A → ℝ≥0∞) (_hW : Measurable W) :
    (∫⁻ z : A × A, W z * ENNReal.ofReal (boxPairDensity u z.1 z.2) ∂μ.prod μ) ≤
      (∫⁻ z : A × A, W z * ENNReal.ofReal
        ((∑ i, u i z.1 ^ 2) * (∑ i, u i z.2 ^ 2)) ∂μ.prod μ) := by
  apply lintegral_mono
  intro z
  have hp := ENNReal.ofReal_le_ofReal (boxPairDensity_le_direct u z.1 z.2)
  exact mul_le_mul_of_nonneg_left hp zero_le

/-- Every occupied orbital uses exactly one spin row, so opposite-spin
exchange vanishes even at distinct spatial positions. -/
theorem boxSpinOrbitals_cross_exchange_zero {p q : ℕ} (a L : Fin 3 → ℝ)
    (ku : Fin p → Fin 3 → ℕ) (kd : Fin q → Fin 3 → ℕ) (x y : Fin 3 → ℝ) :
    (∑ i, boxSpinOrbitals a L ku kd i (x, false) * boxSpinOrbitals a L ku kd i (y, true)) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [boxSpinOrbitals, boxSpinRow]

/-- Opposite spin pairs contribute precisely the direct term. -/
theorem boxSpinOrbitals_opposite_direct {p q : ℕ} (a L : Fin 3 → ℝ)
    (ku : Fin p → Fin 3 → ℕ) (kd : Fin q → Fin 3 → ℕ) (x y : Fin 3 → ℝ) :
    boxPairDensity (boxSpinOrbitals a L ku kd) (x, false) (y, true) =
      (∑ i, boxSpinOrbitals a L ku kd i (x, false) ^ 2) *
        (∑ i, boxSpinOrbitals a L ku kd i (y, true) ^ 2) := by
  unfold boxPairDensity
  rw [boxSpinOrbitals_cross_exchange_zero]
  ring

end ThermalCrystals
