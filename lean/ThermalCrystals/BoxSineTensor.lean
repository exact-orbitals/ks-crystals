import ThermalCrystals.BoxSineOrthogonality
import Mathlib.MeasureTheory.Integral.Pi

/-! Actual product-measure realization of the zero-extended tensor modes. -/
open MeasureTheory
noncomputable section
namespace ThermalCrystals

/-- The displayed tensor formula equals the product of its normalized interval
factors, including on the boundary and outside the box. -/
theorem boxTensorSine_eq_prod (a L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j)
    (k : Fin 3 → ℕ) (x : Fin 3 → ℝ) :
    boxTensorSine a L k x = ∏ j, boxSine1D (a j) (L j) (k j) (x j) := by
  by_cases hx : ∀ j, a j < x j ∧ x j < a j + L j
  · simp only [boxTensorSine, if_pos hx]
    have hv : ∀ j, boxSine1D (a j) (L j) (k j) (x j) =
        Real.sqrt (2 / L j) * Real.sin (((k j + 1 : ℕ) : ℝ) * Real.pi * ((x j - a j) / L j)) := by
      intro j
      exact Set.indicator_of_mem (hx j) _
    simp_rw [hv]
    rw [Finset.prod_mul_distrib]
    have hr : (∏ j, Real.sqrt (2 / L j)) = Real.sqrt (8 / (∏ j, L j)) := by
      rw [← Real.sqrt_prod Finset.univ (x := fun j => 2 / L j)
        (fun j _ => div_nonneg (by norm_num) (hL j).le), Finset.prod_div_distrib]
      norm_num
    rw [hr]
    apply congrArg (fun r => Real.sqrt (8 / (∏ j, L j)) * r)
    apply Finset.prod_congr rfl
    intro j _
    congr 1
    ring
  · have hz : boxTensorSine a L k x = 0 := by simp [boxTensorSine, hx]
    rw [hz]
    obtain ⟨j, hj⟩ : ∃ j, ¬ (a j < x j ∧ x j < a j + L j) := by
      simpa only [not_forall] using hx
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem hj _)

/-- Tensor modes are measurable on the actual spatial product space. -/
theorem boxTensorSine_measurable (a L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j)
    (k : Fin 3 → ℕ) : Measurable (boxTensorSine a L k) := by
  have he : boxTensorSine a L k = fun x => ∏ j, boxSine1D (a j) (L j) (k j) (x j) :=
    funext (boxTensorSine_eq_prod a L hL k)
  rw [he]
  exact Finset.measurable_prod _ (fun j _ =>
    (boxSine1D_measurable (a j) (L j) (k j)).comp (measurable_pi_apply j))

/-- Actual spatial `L²` membership of every zero-extended tensor mode. -/
theorem boxTensorSine_memLp (a L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j)
    (k : Fin 3 → ℕ) :
    MemLp (boxTensorSine a L k) 2 (Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))) := by
  apply (memLp_two_iff_integrable_sq (boxTensorSine_measurable a L hL k).aestronglyMeasurable).2
  have he : (fun x => boxTensorSine a L k x ^ 2) =
      fun x => ∏ j, boxSine1D (a j) (L j) (k j) (x j) ^ 2 := by
    ext x
    rw [boxTensorSine_eq_prod a L hL k, Finset.prod_pow]
  rw [he]
  exact Integrable.fintype_prod (μ := fun _ : Fin 3 => (volume : Measure ℝ))
    (f := fun j x => boxSine1D (a j) (L j) (k j) x ^ 2)
    (fun j => (boxSine1D_memLp (a j) (L j) (hL j) (k j)).integrable_sq)

/-- Distinct frequency triples give orthogonal normalized spatial modes. -/
theorem boxTensorSine_orthonormal (a L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j)
    (k l : Fin 3 → ℕ) :
    (∫ x : Fin 3 → ℝ, boxTensorSine a L k x * boxTensorSine a L l x
      ∂Measure.pi (fun _ => (volume : Measure ℝ))) = if k = l then 1 else 0 := by
  simp_rw [boxTensorSine_eq_prod a L hL, ← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod (fun j x => boxSine1D (a j) (L j) (k j) x *
    boxSine1D (a j) (L j) (l j) x)]
  simp_rw [boxSine1D_orthonormal _ _ (hL _)]
  by_cases he : k = l
  · subst l
    simp
  · obtain ⟨j, hj⟩ : ∃ j, k j ≠ l j := by
      by_contra hc
      push_neg at hc
      exact he (funext hc)
    rw [if_neg he]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

end ThermalCrystals
