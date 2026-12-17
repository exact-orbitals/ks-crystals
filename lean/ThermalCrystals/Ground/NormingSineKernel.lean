import ThermalCrystals.Ground.NormingShiftedResolvent
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Bounded sine propagator at spectral zero and the shifted-resolvent Laplace transform -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ComplexOrder InnerProductSpace CStarAlgebra
namespace ThermalCrystals.Ground

def normingSineKernel (a ρ : ℝ) : ℝ := Real.sqrt ρ * Real.sin (a / Real.sqrt ρ)

theorem normingSineKernel_bound (a ρ : ℝ) : |normingSineKernel a ρ| ≤ Real.sqrt ρ := by
  simpa only [normingSineKernel,abs_mul,abs_of_nonneg (Real.sqrt_nonneg ρ),mul_one] using
    mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (a/Real.sqrt ρ)) (Real.sqrt_nonneg ρ)

theorem normingSineKernel_continuous : Continuous (Function.uncurry normingSineKernel) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : 0 < x.2
  · exact (Real.continuous_sqrt.comp continuous_snd).continuousAt.mul
      ((Real.continuous_sin.continuousAt).comp
        (continuous_fst.continuousAt.div (Real.continuous_sqrt.comp continuous_snd).continuousAt
          (Real.sqrt_pos.mpr hx).ne'))
  · have hz := Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hx)
    change Tendsto (Function.uncurry normingSineKernel) (𝓝 x) (𝓝 (normingSineKernel x.1 x.2))
    rw [normingSineKernel,hz,zero_mul]
    apply squeeze_zero_norm (fun p => normingSineKernel_bound p.1 p.2)
    have ht : Tendsto (fun p : ℝ × ℝ => Real.sqrt p.2) (𝓝 x) (𝓝 (Real.sqrt x.2)) :=
      (Real.continuous_sqrt.comp continuous_snd).tendsto x
    exact hz ▸ ht

theorem normingSineKernel_time_bound (a b ρ : ℝ) : |normingSineKernel a ρ - normingSineKernel b ρ| ≤ |a-b| := by
  by_cases h : Real.sqrt ρ = 0
  · simp [normingSineKernel,h]
  have hp := (Real.sqrt_nonneg ρ).lt_of_ne' h
  rw [normingSineKernel,normingSineKernel,← mul_sub,abs_mul,abs_of_pos hp]
  have est := Real.lipschitzWith_sin.dist_le_mul (a/Real.sqrt ρ) (b/Real.sqrt ρ)
  simp only [Real.dist_eq,NNReal.coe_one,one_mul,← sub_div,abs_div,abs_of_pos hp] at est
  exact (mul_le_mul_of_nonneg_left est hp.le).trans_eq (by field_simp)

private theorem laplace_sine_frequency {κ : ℝ} (hp : 0 < κ) (b : ℝ) :
    (∫ a in Ioi (0:ℝ), Real.exp (-(κ*a))*Real.sin (b*a)) = b/(κ^2+b^2) := by
  let z : ℂ := ⟨-κ,b⟩
  have hn : z.re < 0 := neg_lt_zero.mpr hp
  have H := congrArg Complex.im (integral_exp_mul_complex_Ioi hn 0)
  have im := integral_im (integrableOn_exp_mul_complex_Ioi hn 0)
  calc _ = ∫ a in Ioi (0:ℝ), (Complex.exp (z*(a:ℂ))).im := by
             apply setIntegral_congr_fun measurableSet_Ioi
             intro a _
             simp [Complex.exp_im,Complex.mul_re,Complex.mul_im,z]
       _ = (∫ a in Ioi (0:ℝ), Complex.exp (z*(a:ℂ))).im := im
       _ = _ := by
             simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,neg_div,one_div,Complex.neg_im,
               Complex.inv_im,Complex.normSq_apply,z] at H
             convert H using 1; ring

theorem normingSineKernel_laplace {κ ρ : ℝ} (hk : 0 < κ) (hρ : 0 ≤ ρ) :
    (∫ a in Ioi (0:ℝ), Real.exp (-(κ*a))*normingSineKernel a ρ) = ρ/(1+κ^2*ρ) := by
  by_cases hz : ρ = 0
  · simp [hz,normingSineKernel]
  have hs := (Real.sqrt_pos.mpr (hρ.lt_of_ne' hz)).ne'
  calc _ = Real.sqrt ρ * ∫ a in Ioi (0:ℝ), Real.exp (-(κ*a))*Real.sin ((Real.sqrt ρ)⁻¹*a) := by
             rw [← integral_const_mul]
             apply setIntegral_congr_fun measurableSet_Ioi
             intro a _
             simp only [normingSineKernel,div_eq_inv_mul]
             ring
       _ = _ := by
             rw [laplace_sine_frequency hk]
             field_simp [hs]
             nlinarith [Real.sq_sqrt hρ]

end ThermalCrystals.Ground
