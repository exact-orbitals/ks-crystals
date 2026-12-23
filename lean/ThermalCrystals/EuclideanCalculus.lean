module

public import ThermalCrystals.Defs

/-!
# Calculus in Euclidean space

The gradient and the Laplacian in coordinates, the derivative of the norm, and the integrability
of `1/|x|` and `1/|x|²` near the origin of `ℝ³`.
-/

open MeasureTheory Metric Set
open scoped ContDiff Laplacian

@[expose] public noncomputable section

namespace ThermalCrystals

/-- The unit vector of the coordinate axis `i`. -/
def axisVec (i : Fin 3) : Phys := EuclideanSpace.single i 1

/-- The derivative of `f` at `x` in the direction `v`. -/
abbrev directionalDeriv (v : Phys) (f : Phys → ℝ) (x : Phys) : ℝ := fderiv ℝ f x v

/-- The Coulomb kernel `1/|x|`. -/
def greenBareCoulomb (x : Phys) : ℝ := ‖x‖⁻¹

theorem greenBareCoulomb_locallyIntegrable :
    LocallyIntegrable greenBareCoulomb volume := by
  refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1)
    (by norm_num [Phys]) (by norm_num [Phys]) ?_ measurable_norm.inv.aestronglyMeasurable
  exact ae_of_all _ (fun x => by simp [greenBareCoulomb, Real.rpow_neg_one])

theorem ae_phys_ne_zero : ∀ᵐ x ∂(volume : Measure Phys), x ≠ 0 := by
  rw [ae_iff]
  simp

theorem gradient_apply_single (f : Phys → ℝ) (x : Phys) (j : Fin 3) :
    gradient f x j = fderiv ℝ f x (EuclideanSpace.single j 1) := by
  calc gradient f x j = inner ℝ (gradient f x) (EuclideanSpace.single j (1 : ℝ)) := by
        rw [EuclideanSpace.inner_single_right]; simp
    _ = _ := by rw [gradient, InnerProductSpace.toDual_symm_apply]

/-- The Laplacian is the sum of the second derivatives along the axes. -/
theorem laplacian_eq_sum_fderiv {f : Phys → ℝ} (hf : ContDiff ℝ ∞ f) (x : Phys) :
    Δ f x = ∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single i 1)) x
      (EuclideanSpace.single i 1) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin 3) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply]
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by simp)).differentiable (by simp)
  rw [fderiv_clm_apply (hd x) (differentiableAt_const _)]
  simp

theorem contDiff_laplacian {f : Phys → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (Δ f) := by
  have hd {g : Phys → ℝ} (hg : ContDiff ℝ ∞ g) (v : Phys) :
      ContDiff ℝ ∞ fun y => fderiv ℝ g y v :=
    (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  rw [show Δ f = _ from funext (laplacian_eq_sum_fderiv hf)]
  exact ContDiff.sum fun i _ => hd (hd hf _) _

theorem tsupport_laplacian_subset {f : Phys → ℝ} : tsupport (Δ f) ⊆ tsupport f := by
  apply closure_minimal _ isClosed_closure
  intro x hx
  by_contra out
  have hn : x ∉ Function.support (iteratedFDeriv ℝ 2 f) :=
    fun mem => out (tsupport_iteratedFDeriv_subset 2 (subset_tsupport _ mem))
  apply hx
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp [Function.notMem_support.mp hn]

theorem hasCompactSupport_laplacian {f : Phys → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (Δ f) :=
  hf.of_isClosed_subset (isClosed_tsupport _) tsupport_laplacian_subset

/-- Away from the origin the derivative of the norm is the unit vector of the position. -/
theorem hasFDerivAt_euclidean_norm {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hn := norm_pos_iff.mpr hx
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (by positivity)
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  apply h.congr_fderiv
  ext
  simp
  field_simp

theorem contDiffAt_inv_norm {x : Phys} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y : Phys => ‖y‖⁻¹) x :=
  (contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)

/-- `1/|x|` is integrable on every ball about the origin of `ℝ³`. -/
theorem integrableOn_inv_norm_ball (R : ℝ) :
    IntegrableOn (fun y : Phys => 1 / ‖y‖) (ball (0 : Phys) R) := by
  have hfin : Module.finrank ℝ Phys = 3 := by simp
  refine (integrableOn_fun_norm_addHaar (μ := (volume : Measure Phys))
    (f := fun s : ℝ => 1 / s)).mpr ?_
  rw [hfin]
  refine (continuous_id.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
    (fun s hs => ?_) measurableSet_Ioo
  have hs0 : s ≠ 0 := hs.1.ne'
  simp only [id, smul_eq_mul]
  field_simp

theorem locallyIntegrable_inv_norm_sq : LocallyIntegrable (fun x : Phys => ‖x‖⁻¹ ^ 2) volume := by
  refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 2)
    (by norm_num [Phys]) (by norm_num [Phys]) ?_ (measurable_norm.inv.pow_const 2).aestronglyMeasurable
  exact ae_of_all _ fun x => by simp [inv_pow]

end ThermalCrystals
