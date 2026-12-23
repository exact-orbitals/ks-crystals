module

public import ThermalCrystals.Ground.AxisBootstrapAffine
public import ThermalCrystals.Ground.AxisBootstrapParametric

/-! # An exact compactly supported Laplacian for each dyadic difference -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology ContDiff
namespace ThermalCrystals.Ground.AxisBootstrap

/-- The scaled radial potential with logarithmic scale as parameter. -/
def logPotential (d : ℕ) (p : Chart d × ℝ) :=
  Real.exp (((dimension d:ℝ)-2)*p.2)*potential d (Real.exp p.2 • p.1)

private theorem logPotential_smooth (d : ℕ) : ContDiff ℝ ∞ (logPotential d) := by
  unfold logPotential
  exact ((contDiff_const.mul contDiff_snd).exp).mul
    ((potential_smooth d).comp (contDiff_snd.exp.smul contDiff_fst))

/-- Integrating in log scale keeps the family jointly smooth with the logarithmic parameter. Its
Laplacian is the difference of two consecutive mollifiers. -/
def differenceTest (d : ℕ) (z : Chart d) :=
  ∫ u in Icc 0 (Real.log 2), logPotential d (z,u)

theorem differenceTest_smooth (d : ℕ) : ContDiff ℝ ∞ (differenceTest d) :=
  (logPotential_smooth d).parametric_integral isCompact_Icc (Subset.rfl) measure_Icc_lt_top.ne

theorem differenceTest_zero {d : ℕ} {z : Chart d} (hz : 1≤‖z‖) : differenceTest d z=0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro u hu
  have he : 1≤Real.exp u := Real.one_le_exp hu.1
  have hr : 1 ≤ ‖Real.exp u • z‖ := by
    rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact one_le_mul_of_one_le_of_one_le he hz
  simp [logPotential,potential_zero hr]

theorem differenceTest_compact (d : ℕ) : HasCompactSupport (differenceTest d) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Chart d) 1)
  intro z hz
  by_contra hn
  rw [mem_closedBall_zero_iff] at hn
  exact hz (differenceTest_zero (le_of_not_ge hn))

private theorem logPotential_laplacian {d : ℕ} (u : ℝ) (z : Chart d) :
    laplacian (fun x => logPotential d (x,u)) z =
      Real.exp ((dimension d:ℝ)*u)*laplacian (potential d) (Real.exp u • z) := by
  have h := affine_laplacian (potential_smooth d) (Real.exp (((dimension d:ℝ)-2)*u)) (Real.exp u) 0 z
  simp only [zero_add] at h
  rw [show Real.exp (((dimension d:ℝ)-2)*u)*Real.exp u^2 = Real.exp ((dimension d:ℝ)*u) from by
    rw [pow_two,← Real.exp_add,← Real.exp_add]; congr 1; ring] at h
  exact h

/-- The normalized kernel at logarithmic scale. -/
private def logKernel {d : ℕ} (z : Chart d) (u : ℝ) :=
  Real.exp ((dimension d:ℝ)*u) * kernel d (Real.exp u • z)

private theorem logKernel_smooth {d : ℕ} (z : Chart d) : ContDiff ℝ ∞ (logKernel z) :=
  (contDiff_const.mul contDiff_id).exp.mul
    ((kernel_smooth d).comp (contDiff_id.exp.smul contDiff_const))

private theorem logKernel_deriv {d : ℕ} (z : Chart d) (u : ℝ) :
    HasDerivAt (logKernel z) (-laplacian (fun x => logPotential d (x,u)) z) u := by
  have h₁ := (((hasDerivAt_id u).const_mul (dimension d:ℝ)).exp)
  have h₂ := (((kernel_smooth d).differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt
    u ((Real.hasDerivAt_exp u).smul_const z)
  convert h₁.mul h₂ using 1
  · rfl
  · rw [logPotential_laplacian,laplacian_potential]
    simp only [mul_one,Function.comp_apply,id]
    ring

/-- The Laplacian of the dyadic test equals the difference of the two dilated kernels. -/
theorem differenceTest_laplacian {d : ℕ} (z : Chart d) :
    laplacian (differenceTest d) z = kernel d z - (2:ℝ)^(dimension d)*kernel d ((2:ℝ)•z) := by
  change laplacian (fun w => ∫ u in Icc 0 (Real.log 2), logPotential d (w,u)) z = _
  rw [laplacian_setIntegral (logPotential_smooth d) _ isCompact_Icc]
  have hder : deriv (logKernel z) = fun u => -laplacian (fun x => logPotential d (x,u)) z :=
    funext fun u => (logKernel_deriv z u).deriv
  have hint : IntervalIntegrable (deriv (logKernel z)) volume 0 (Real.log 2) := ((logKernel_smooth z).continuous_deriv (by simp)).intervalIntegrable 0 (Real.log 2)
  rw [hder] at hint
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := Real.log 2)
    (fun u _ => logKernel_deriv z u) hint
  rw [intervalIntegral.integral_of_le (Real.log_nonneg (by norm_num)),integral_neg] at key
  rw [integral_Icc_eq_integral_Ioc]
  simp only [logKernel,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2),
    mul_zero,Real.exp_zero,one_smul,one_mul] at key
  linarith

end ThermalCrystals.Ground.AxisBootstrap
