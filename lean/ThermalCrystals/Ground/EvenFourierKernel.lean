module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# The integral of the kernel for even functions

For `ξ ∈ ℝ^(n+1)` and `r > 0` the function `min((r‖ξ‖)⁴, 1) / ‖ξ‖^(n+4)` is integrable, and its
integral is `r³` times the integral for `r = 1`.
-/

@[expose] public noncomputable section
open MeasureTheory Metric Set
open scoped Topology
namespace ThermalCrystals.Ground.EvenFourier

/-- The space `ℝ^(n+1)`. -/
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin (n+1))

/-- The function `min(s⁴, 1) / s^(n+4)` of the radius `s`. -/
def unitProfile (n : ℕ) (s : ℝ) : ℝ := min (s^4) 1 / s^(n+4)

/-- The function `min((r‖ξ‖)⁴, 1) / ‖ξ‖^(n+4)` on `ℝ^(n+1)`. -/
def kernelSq (n : ℕ) (r : ℝ) (ξ : Space n) : ℝ := min ((r*‖ξ‖)^4) 1 / ‖ξ‖^(n+4)

private theorem integral_profile (n : ℕ) : Integrable (fun ξ : Space n => unitProfile n ‖ξ‖) := by
  rw [integrable_fun_norm_addHaar volume]
  simp only [Space,finrank_euclideanSpace_fin,Nat.add_sub_cancel]
  let g (s : ℝ) := s^n • unitProfile n s
  have low : IntegrableOn g (Ioc 0 1) := by
    apply (integrableOn_const (C := (1:ℝ)) (μ := volume) (s := Ioc (0:ℝ) 1) (by simp)).congr_fun _ measurableSet_Ioc
    intro s hs
    have hp := hs.1
    have hs4 : s^4≤1 := pow_le_one₀ hp.le hs.2
    change 1=s^n*(min (s^4) 1/s^(n+4))
    rw [min_eq_left hs4,pow_add]
    field_simp
  have high : IntegrableOn g (Ioi 1) := by
    have ih := integrableOn_Ioi_rpow_of_lt (by norm_num : (-4:ℝ)< -1) (by norm_num : (0:ℝ)<1)
    apply ih.congr_fun _ measurableSet_Ioi
    intro s hs
    have hp : 0<s := by linarith [mem_Ioi.mp hs]
    have hs4 : 1≤s^4 := one_le_pow₀ (mem_Ioi.mp hs).le
    change s^(-4:ℝ)=s^n*(min (s^4) 1/s^(n+4))
    rw [min_eq_right hs4,pow_add,show (-4:ℝ) = -(4:ℕ) by norm_num,Real.rpow_neg hp.le]
    simp only [Real.rpow_natCast]
    field_simp
  exact (low.union high).mono_set (Ioi_subset_Ioc_union_Ioi (a := 0) (b := 1))

private theorem kernel_scale {n : ℕ} {r : ℝ} (hr : 0<r) (ξ : Space n) :
    kernelSq n r ξ = r^(n+4)*unitProfile n ‖r • ξ‖ := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  unfold kernelSq unitProfile
  rw [mul_pow r ‖ξ‖ (n+4),mul_comm (r^(n+4)) (‖ξ‖^(n+4)),mul_div_assoc',mul_comm (r^(n+4)),mul_div_mul_right _ _ (pow_ne_zero _ hr.ne')]

/-- The kernel is integrable, and its integral at `r` is `r³` times its integral at `1`. -/
theorem kernelSq_integral (n : ℕ) {r : ℝ} (hr : 0<r) :
    Integrable (kernelSq n r) ∧
    (∫ ξ : Space n, kernelSq n r ξ) = r^3 * ∫ ξ : Space n, kernelSq n 1 ξ := by
  have unit (ξ : Space n) : kernelSq n 1 ξ = unitProfile n ‖ξ‖ := by simp only [kernelSq,unitProfile,one_mul]
  have hi : Integrable (fun ξ : Space n => unitProfile n ‖r • ξ‖) volume :=
    (integral_profile n).comp_smul hr.ne'
  have changeVar := Measure.integral_comp_smul_of_nonneg volume (fun ξ : Space n => unitProfile n ‖ξ‖) r (hR := hr.le)
  simp only [Space,finrank_euclideanSpace_fin,smul_eq_mul] at changeVar
  constructor
  · exact (hi.const_mul (r^(n+4))).congr (.of_forall fun ξ => (kernel_scale hr ξ).symm)
  · calc (∫ ξ : Space n, kernelSq n r ξ) = ∫ ξ : Space n, r^(n+4)*unitProfile n ‖r • ξ‖ :=
           integral_congr_ae (.of_forall (kernel_scale hr))
         _ = r^(n+4)*((r^(n+1))⁻¹*(∫ ξ : Space n, unitProfile n ‖ξ‖)) := by rw [integral_const_mul,changeVar]
         _ = r^3*(∫ ξ : Space n, unitProfile n ‖ξ‖) := by rw [show n+4=n+1+3 by omega,pow_add r (n+1)];field_simp
         _ = r^3*(∫ ξ : Space n, kernelSq n 1 ξ) := by simp_rw [unit]

end ThermalCrystals.Ground.EvenFourier
