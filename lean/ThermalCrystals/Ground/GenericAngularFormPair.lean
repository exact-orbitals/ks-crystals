import ThermalCrystals.Ground.GenericAngularPolynomial
import ThermalCrystals.Ground.GenericAngularRegularization
import ThermalCrystals.Ground.GenericAngularWeakForm

/-! # Taylor form remainders in the angular energy test -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ThermalCrystals.Ground.ColumnEngine

/-- Integral of the product of two nonnegative L² functions in their energy norms. -/
theorem angular_integral_cauchy {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hn : 0 ≤ᵐ[μ] f) (hm : 0 ≤ᵐ[μ] g) :
    (∫ x, f x*g x ∂μ) ≤ Real.sqrt (∫ x, (f x)^2 ∂μ)*Real.sqrt (∫ x, (g x)^2 ∂μ) := by
  have hf' : MemLp f (ENNReal.ofReal 2) μ := by simpa using hf
  have hg' : MemLp g (ENNReal.ofReal 2) μ := by simpa using hg
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two hn hm hf' hg'
  simpa only [Real.rpow_two,←Real.sqrt_eq_rpow] using h

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℂ Q]

end ThermalCrystals.Ground.ColumnEngine
