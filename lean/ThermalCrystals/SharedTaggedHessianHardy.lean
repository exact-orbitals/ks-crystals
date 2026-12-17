import ThermalCrystals.CoulombHardy
import Mathlib.Algebra.Order.Chebyshev

/-! The unscreened short Coulomb field in a frozen configuration. The
constant depends only on the number and weights of the poles selected in
that configuration. It is independent of the full particle number. -/
noncomputable section
open MeasureTheory
namespace ThermalCrystals.PhysicalBoundary.TaggedHessian
open AdjointCoulomb

theorem many_pole_hardy {ι : Type*} (J : Finset ι) (a : ι → Phys) (c : ι → ℝ)
    (f : Phys → ℝ) (g : Phys → Phys) (h : RealAnalysis.H1.IsH1Gradient f g) :
    let V (y : Phys) := ∑ j ∈ J,c j/‖y-a j‖
    Integrable (fun y => V y^2*f y^2) volume ∧
      (∫ y,V y^2*f y^2) ≤ 4*J.card*(∑ j ∈ J,c j^2)*(∫ y,‖g y‖^2) := by
  intro V
  let Q j (y : Phys) := c j^2*(f y^2/‖y-a j‖^2)
  let G := ∫ y,‖g y‖^2
  have hQ j : Integrable (Q j) volume := (hardy_inverseSquare_h1 (a j) h).1.const_mul _
  have hQb j : (∫ y,Q j y) ≤ c j^2*(4*G) := by
    rw [show (∫ y,Q j y)=c j^2*(∫ y,f y^2/‖y-a j‖^2) from integral_const_mul ..]
    exact mul_le_mul_of_nonneg_left (hardy_inverseSquare_h1 (a j) h).2 (sq_nonneg _)
  have mV : Measurable V := Finset.measurable_fun_sum _ fun j _ => measurable_const.div (continuous_id.sub continuous_const).norm.measurable
  have pt y : V y^2*f y^2 ≤ J.card*(∑ j ∈ J,Q j y) := by
    have CS := sq_sum_le_card_mul_sum_sq (s:=J) (f:=fun j => c j/‖y-a j‖)
    apply (mul_le_mul_of_nonneg_right CS (sq_nonneg (f y))).trans_eq
    rw [mul_assoc,Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    dsimp [Q]
    rw [div_pow]
    ring
  have rhs := (integrable_finsetSum J (fun j _ => hQ j)).const_mul (J.card:ℝ)
  have hL : Integrable (fun y => V y^2*f y^2) volume := rhs.mono'
    ((mV.pow_const 2).aestronglyMeasurable.mul (h.1.aestronglyMeasurable.pow 2))
    (.of_forall fun y => (Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))).le.trans (pt y))
  refine ⟨hL,(integral_mono hL rhs pt).trans ?_⟩
  rw [integral_const_mul,integral_finsetSum J (fun j _ => hQ j)]
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s:=J) (fun j _ => hQb j)) (Nat.cast_nonneg J.card)).trans_eq
  rw [←Finset.sum_mul]; ring

end ThermalCrystals.PhysicalBoundary.TaggedHessian
