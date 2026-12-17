import ThermalCrystals.Ground.TwoHoleTailPhysicalDriftSource
import ThermalCrystals.Ground.TwoHoleTailYShiftHardy

/-! The two Hardy factors for the mixed drift use the test and all
three first-y limits. The estimate is local in x. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)

private theorem sqrt_mass {a : Phys → ℝ} (ma : Integrable a μ) (na : ∀ x, 0 ≤ a x) :
    MemLp (fun x => Real.sqrt (a x)) 2 μ := by
  refine (memLp_two_iff_integrable_sq_norm
    (Real.continuous_sqrt.comp_aestronglyMeasurable ma.aestronglyMeasurable)).mpr ?_
  apply ma.congr
  filter_upwards with x
  simp only [Function.comp_apply, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (na x)]

theorem physical_sqrt_pair {φ : Phys → ℂ} {a b : Phys → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (ma : Integrable a μ) (mb : Integrable b μ)
    (na : ∀ x, 0 ≤ a x) (nb : ∀ x, 0 ≤ b x)
    (point : ∀ᵐ x ∂μ, ‖φ x‖ ≤ C * Real.sqrt (a x) * Real.sqrt (b x)) :
    ‖∫ x, φ x‖ ≤ C * Real.sqrt (∫ x, a x) * Real.sqrt (∫ x, b x) := by
  have m₁ := sqrt_mass ma na
  have m₂ := sqrt_mass mb nb
  have cs := angular_integral_cauchy m₁ m₂
    (.of_forall fun _ => Real.sqrt_nonneg _) (.of_forall fun _ => Real.sqrt_nonneg _)
  have sq₁ : (fun x => Real.sqrt (a x)^2) = a := funext fun x => Real.sq_sqrt (na x)
  have sq₂ : (fun x => Real.sqrt (b x)^2) = b := funext fun x => Real.sq_sqrt (nb x)
  rw [sq₁, sq₂] at cs
  calc
    _ ≤ ∫ x, C * (Real.sqrt (a x) * Real.sqrt (b x)) := by
      apply norm_integral_le_of_norm_le ((m₁.integrable_mul m₂).const_mul C)
      filter_upwards [point] with x hx
      change ‖φ x‖ ≤ C * (Real.sqrt (a x) * Real.sqrt (b x))
      simpa only [mul_assoc] using hx
    _ ≤ _ := by
      rw [integral_const_mul, mul_assoc C]
      exact mul_le_mul_of_nonneg_left cs hC

namespace TransverseDomain

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K]

local notation "H" => Lp K 2 μ

/-- Apply at p = h+k. The shifted source gradient is measured at
its own center, with the same constant for all shifts. -/
theorem physical_double_drift_integral (p : Phys) (A : H) (U : Fin 3 → H)
    (dA : Fin 3 → H) (dU : Fin 3 → Fin 3 → H)
    (hA : HasHilbertWeakGradient (fun y => A y) (fun i y => dA i y))
    (hU : ∀ i, HasHilbertWeakGradient (fun y => U i y) (fun j y => dU i j y))
    (φ : Phys → ℂ)
    (point : ∀ᵐ y ∂μ, ‖φ y‖ ≤ 8 * (‖A y‖ / ‖y‖) *
      (Real.sqrt (∑ i, ‖U i (y+p)‖^2) / ‖y+p‖)) :
    ‖∫ y, φ y‖ ≤ 32 * Real.sqrt (∑ i, ‖dA i‖^2) *
      Real.sqrt (∑ i, ∑ j, ‖dU i j‖^2) := by
  let a := fun y => ‖A y‖^2 / ‖y‖^2
  let b := fun y => ∑ i, ‖U i y‖^2 / ‖y‖^2
  obtain ⟨ia, ba⟩ := hardy_lp A dA hA
  have iu (i : Fin 3) : Integrable (fun y => ‖U i y‖^2 / ‖y‖^2) μ :=
    (hardy_lp (U i) (dU i) (hU i)).1
  have ib : Integrable b μ := integrable_finsetSum _ fun i _ => iu i
  have bb : (∫ y, b (y+p)) ≤ 4 * ∑ i, ∑ j, ‖dU i j‖^2 := by
    rw [integral_add_right_eq_self b p]
    unfold b
    rw [integral_finsetSum _ (fun i _ => iu i), Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (hardy_lp (U i) (dU i) (hU i)).2
  have na (y : Phys) : 0 ≤ a y := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have nb (y : Phys) : 0 ≤ b y :=
    Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
  have localBound (y : Phys) : Real.sqrt (b y) = Real.sqrt (∑ i, ‖U i y‖^2) / ‖y‖ := by
    unfold b
    rw [← Finset.sum_div, Real.sqrt_div (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sqrt_sq (norm_nonneg _)]
  have first : ‖∫ y, φ y‖ ≤ 8 * Real.sqrt (∫ y, a y) * Real.sqrt (∫ y, b (y+p)) := by
    refine physical_sqrt_pair (by norm_num) ia (ib.comp_add_right p) na (fun y => nb (y+p)) ?_
    filter_upwards [point] with y hy
    rw [localBound, show Real.sqrt (a y) = ‖A y‖ / ‖y‖ by
      unfold a
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]]
    exact hy
  have ha := Real.sqrt_le_sqrt ba
  have hb := Real.sqrt_le_sqrt bb
  have four : Real.sqrt 4 = 2 := by
    simpa only [show (2:ℝ)^2 = 4 by norm_num] using Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), four] at ha hb
  exact first.trans ((mul_le_mul
    (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 8)) hb
    (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring))

end TransverseDomain
end ThermalCrystals.Ground.ColumnEngine
