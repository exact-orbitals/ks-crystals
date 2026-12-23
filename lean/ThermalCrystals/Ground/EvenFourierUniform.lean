module

public import ThermalCrystals.Ground.EvenFourierEstimate
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# One constant for all dimensions

The integral of `kernelSq n 1` is the area of the unit sphere in `ℝ^(n+1)` times `4/3`, and the
area is at most `e^{4π}` in every dimension.
-/

@[expose] public noncomputable section
open MeasureTheory Real Metric Set
namespace ThermalCrystals.Ground.EvenFourier

/-- The area of the unit sphere in `ℝ^(n+1)`. -/
private def area (n : ℕ) : ℝ := (n+1 : ℝ) * volume.real (ball (0 : Space n) 1)

private theorem area_nonneg (n : ℕ) : 0 ≤ area n := by unfold area; positivity

private theorem polar (n : ℕ) (f : ℝ → ℝ) :
    ∫ x : Space n, f ‖x‖ = area n * ∫ r in Ioi (0 : ℝ), r ^ n * f r := by
  rw [integral_fun_norm_addHaar volume]
  simp [Space,area,nsmul_eq_mul,mul_assoc]

/-- The area is at most `e^{4π}`, because the Gaussian integral over `1 ≤ r ≤ 2` is at least
`e^{-4π}` in every dimension. -/
private theorem area_le (n : ℕ) : area n ≤ exp (4 * π) := by
  let f (r : ℝ) := exp (-π * r ^ 2)
  have gauss : ∫ x : Space n, f ‖x‖ = 1 := by
    simpa [f,Real.pi_ne_zero] using GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Space n) Real.pi_pos
  have gp := polar n f
  rw [gauss] at gp
  let radial (r : ℝ) := r ^ n * f r
  have hi : IntegrableOn radial (Ioi 0) := by
    by_contra h
    change 1 = area n * ∫ r in Ioi (0 : ℝ), radial r at gp
    rw [integral_undef h,mul_zero] at gp
    norm_num at gp
  have hsub : Ioc (1:ℝ) 2 ⊆ Ioi 0 := fun r hr => mem_Ioi.mpr (by linarith [hr.1])
  have low : exp (-4*π) ≤ ∫ r in Ioi (0:ℝ), radial r := calc
    exp (-4*π) = ∫ _r in Ioc (1:ℝ) 2, exp (-4*π) := by norm_num
    _ ≤ ∫ r in Ioc (1:ℝ) 2, radial r := by
      apply setIntegral_mono_on (integrableOn_const (by simp)) (hi.mono_set hsub) measurableSet_Ioc
      intro r hr
      have hp : 0≤r := by linarith [hr.1]
      have hr2 := pow_le_pow_left₀ hp hr.2 2
      have e : exp (-4*π) ≤ f r := Real.exp_le_exp.mpr (by nlinarith [mul_nonneg Real.pi_pos.le (show 0≤4-r^2 by linarith)])
      exact e.trans (le_mul_of_one_le_left (exp_pos _).le (one_le_pow₀ hr.1.le))
    _ ≤ _ := setIntegral_mono_set hi (ae_restrict_mem measurableSet_Ioi |>.mono fun r hr =>
      mul_nonneg (pow_nonneg (mem_Ioi.mp hr).le _) (exp_pos _).le) (Filter.Eventually.of_forall hsub)
  have hbound := mul_le_mul_of_nonneg_left low (area_nonneg n)
  change _ ≤ area n * ∫ r in Ioi (0:ℝ), r^n * f r at hbound
  rw [← gp, show -4*π = -(4*π) by ring, Real.exp_neg] at hbound
  have hd : area n / exp (4*π) ≤ 1 := by simpa [div_eq_mul_inv] using hbound
  simpa using (div_le_iff₀ (Real.exp_pos (4*π))).mp hd

private theorem unit_integral (n : ℕ) : (∫ ξ : Space n, kernelSq n 1 ξ) = area n * (4/3) := by
  have k (ξ : Space n) : kernelSq n 1 ξ = unitProfile n ‖ξ‖ := by simp [kernelSq,unitProfile]
  simp_rw [k]
  rw [polar]
  congr 1
  let a (r : ℝ) := r^n * unitProfile n r
  have low (r : ℝ) (hr : r ∈ Ioc (0:ℝ) 1) : a r = 1 := by
    dsimp [a,unitProfile]
    rw [min_eq_left (pow_le_one₀ hr.1.le hr.2),pow_add]
    field_simp [hr.1.ne']
  have high (r : ℝ) (hr : r ∈ Ioi (1:ℝ)) : a r = r^(-4:ℝ) := by
    have hp : 0<r := by linarith [mem_Ioi.mp hr]
    dsimp [a,unitProfile]
    rw [min_eq_right (one_le_pow₀ (mem_Ioi.mp hr).le),pow_add,
      show (-4:ℝ) = -(4:ℕ) by norm_num,Real.rpow_neg hp.le,Real.rpow_natCast]
    field_simp [hp.ne']
  have il := (integrableOn_const (C := (1:ℝ)) (μ := volume) (s := Ioc (0:ℝ) 1) (by simp)).congr_fun
    (fun r hr => (low r hr).symm) measurableSet_Ioc
  have ih := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-4:ℝ)< -1) (by norm_num : (0:ℝ)<1)).congr_fun
    (fun r hr => (high r hr).symm) measurableSet_Ioi
  have un : Ioi (0:ℝ) = Ioc 0 1 ∪ Ioi 1 := by ext r; simp
  change (∫ r in Ioi (0:ℝ), a r) = _
  rw [un,setIntegral_union (by apply Set.disjoint_left.mpr;intro x hx hy;linarith [hx.2,mem_Ioi.mp hy])
    measurableSet_Ioi il ih,setIntegral_congr_fun measurableSet_Ioc low,setIntegral_congr_fun measurableSet_Ioi high,
    integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]
  norm_num

/-- A constant for the estimate in all dimensions and all Hilbert spaces. -/
def absoluteConstant : ℝ := phaseConstant * Real.sqrt (Real.exp (4 * Real.pi) * (4/3))

/-- The constant in dimension `n + 1` is at most the common one. -/
theorem constant_le_absolute (n : ℕ) : constant n ≤ absoluteConstant := by
  unfold constant absoluteConstant
  rw [unit_integral]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (area_le n) (by norm_num))) phaseConstant_pos.le

end ThermalCrystals.Ground.EvenFourier
