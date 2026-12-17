import ThermalCrystals.Ground.TwoHoleTailShiftLeavesStatements

/-!
# Proof of the `ShiftCutoffGradient` leaf: shift and cutoff preserve the Hilbert weak gradient

For `ψ = φ η`, the weak gradient of `f` tested against the translate `ψ(· - h)` and the change of
variables `x = y + h` give `∫ ∂_v ψ • f(· + h) = -∫ ψ • ∑ₐ vₐ • gₐ(· + h)`; the Leibniz rule for
`∂_v (φ η)` then moves `∂_v η` to the other side.
-/

noncomputable section

open MeasureTheory
open scoped ContDiff

namespace ThermalCrystals.Ground

universe u

namespace ShiftCutoffGradient

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- A compactly supported continuous cutoff times a shifted locally integrable function is
integrable. -/
theorem integrable_cutoff_shift {f : Phys → B} (hf : LocallyIntegrable f volume) {ψ : Phys → ℝ}
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (h : Phys) :
    Integrable (fun y => ψ y • f (y + h)) volume := by
  have h1 : Integrable (fun x => ψ (x + -h) • f x) volume :=
    hf.integrable_smul_left_of_hasCompactSupport (hψ.comp (continuous_id.add continuous_const))
      (hψc.comp_homeomorph (Homeomorph.addRight (-h)))
  simpa using h1.comp_add_right h

theorem sum_single (v : Phys) : v = ∑ a : Fin 3, v a • (EuclideanSpace.single a (1 : ℝ) : Phys) := by
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

end ShiftCutoffGradient

theorem shiftCutoffGradient_shiftCutoff_weakGradient_holds : shiftCutoffGradient_shiftCutoff_weakGradient_statement.{u} := by
  intro B _ _ _ f g hf hg hw η hη hηc h φ hφ hφc v
  have hη1 : Differentiable ℝ η := hη.differentiable (by simp)
  have hφ1 : Differentiable ℝ φ := hφ.differentiable (by simp)
  set ψ : Phys → ℝ := fun y => φ y * η y with hψdef
  have hψ : ContDiff ℝ ∞ ψ := hφ.mul hη
  have hψc : HasCompactSupport ψ := hφc.mul_right
  -- the weak gradient of `f` against the translated test
  have key := hw (fun x => ψ (x + -h)) (hψ.comp (contDiff_id.add contDiff_const))
    (hψc.comp_homeomorph (Homeomorph.addRight (-h))) v
  have e1 : ∫ y, fderiv ℝ ψ y v • f (y + h) =
      ∫ x, fderiv ℝ (fun x => ψ (x + -h)) x v • f x := by
    rw [← integral_add_right_eq_self (fun x => fderiv ℝ (fun x => ψ (x + -h)) x v • f x) h]
    congr 1; ext y
    simp only [fderiv_comp_add_right, add_neg_cancel_right]
  have e2 : ∫ y, ψ y • ∑ a, v a • g a (y + h) =
      ∫ x, ψ (x + -h) • ∑ a, v a • g a x := by
    rw [← integral_add_right_eq_self (fun x => ψ (x + -h) • ∑ a, v a • g a x) h]
    congr 1; ext y
    simp only [add_neg_cancel_right]
  rw [← e1, ← e2] at key
  -- integrability of the pieces
  have hLf : LocallyIntegrable f volume := hf
  have hdφ : Continuous (fun y => fderiv ℝ φ y v) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφc : HasCompactSupport (fun y => fderiv ℝ φ y v) :=
    (hφc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Phys →L[ℝ] ℝ => L v) (by simp)
  have hdη : Continuous (fun y => fderiv ℝ η y v) :=
    (hη.continuous_fderiv (by simp)).clm_apply continuous_const
  have iA : Integrable (fun y => (fderiv ℝ φ y v * η y) • f (y + h)) volume :=
    ShiftCutoffGradient.integrable_cutoff_shift hLf (hdφ.mul hη.continuous) (hdφc.mul_right) h
  have iB : Integrable (fun y => (φ y * fderiv ℝ η y v) • f (y + h)) volume :=
    ShiftCutoffGradient.integrable_cutoff_shift hLf (hφ.continuous.mul hdη) (hφc.mul_right) h
  have iG : Integrable (fun y => ψ y • ∑ a, v a • g a (y + h)) volume := by
    simp only [Finset.smul_sum, smul_smul]
    refine integrable_finsetSum _ fun a _ => ?_
    exact ShiftCutoffGradient.integrable_cutoff_shift (hg a) ((hψ.continuous).mul continuous_const)
      (hψc.mul_right) h
  -- Leibniz expansion of the test derivative
  have hderiv : ∀ y, fderiv ℝ ψ y v • f (y + h) =
      (fderiv ℝ φ y v * η y) • f (y + h) + (φ y * fderiv ℝ η y v) • f (y + h) := by
    intro y
    have : fderiv ℝ ψ y v = fderiv ℝ φ y v * η y + φ y * fderiv ℝ η y v := by
      simp only [hψdef]
      rw [fderiv_fun_mul (hφ1 y) (hη1 y)]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
    rw [this, add_smul]
  simp only [hderiv] at key
  rw [integral_add iA iB] at key
  -- the target
  have hsum : ∀ y, fderiv ℝ η y v = ∑ a, v a * fderiv ℝ η y (EuclideanSpace.single a (1 : ℝ)) := by
    intro y
    conv_lhs => rw [ShiftCutoffGradient.sum_single v]
    simp [map_sum]
  have hrhs : ∀ y, φ y • ∑ a, v a • (η y • g a (y + h) +
      fderiv ℝ η y (EuclideanSpace.single a 1) • f (y + h)) =
      ψ y • ∑ a, v a • g a (y + h) + (φ y * fderiv ℝ η y v) • f (y + h) := by
    intro y
    have h1 : ∑ a, v a • (η y • g a (y + h) +
        fderiv ℝ η y (EuclideanSpace.single a 1) • f (y + h)) =
        η y • ∑ a, v a • g a (y + h) +
          (∑ a, v a * fderiv ℝ η y (EuclideanSpace.single a (1 : ℝ))) • f (y + h) := by
      simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum, Finset.sum_smul, smul_smul]
      congr 1
      exact Finset.sum_congr rfl fun a _ => by rw [mul_comm]
    rw [h1, ← hsum y, smul_add, smul_smul, smul_smul]
  have hI : ∫ x, φ x • ∑ a, v a • (η x • g a (x + h) +
      fderiv ℝ η x (EuclideanSpace.single a 1) • f (x + h)) =
      (∫ x, ψ x • ∑ a, v a • g a (x + h)) + ∫ x, (φ x * fderiv ℝ η x v) • f (x + h) := by
    simp only [hrhs]
    exact integral_add iG iB
  rw [hI]
  have hA : ∫ x, fderiv ℝ φ x v • (η x • f (x + h)) = ∫ x, (fderiv ℝ φ x v * η x) • f (x + h) := by
    simp only [smul_smul]
  rw [hA]
  rw [eq_neg_iff_add_eq_zero] at key ⊢
  rw [← key]
  abel

end ThermalCrystals.Ground
