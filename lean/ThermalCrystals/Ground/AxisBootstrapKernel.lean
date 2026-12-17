import ThermalCrystals.Ground.AxisBootstrapChartMass
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Compact radial kernels for testing the local distributional equation -/

noncomputable section
open MeasureTheory Metric Set Filter Function
open scoped Topology ContDiff
namespace ThermalCrystals.Ground.AxisBootstrap

/-- The square of the physical joint Euclidean radius on the product chart. -/
def energy {d : ℕ} (z : Chart d) := ‖z.1‖^2+‖z.2‖^2

private def profile (s : ℝ) := Real.smoothTransition (1-s)

private theorem profile_smooth : ContDiff ℝ ∞ profile :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

private def primitive (s : ℝ) := (1/2:ℝ) * ∫ x in s..1, profile x

private theorem primitive_derivative (s : ℝ) : HasDerivAt primitive (-(profile s)/2) s := by
  have h := intervalIntegral.integral_hasDerivAt_left
    (profile_smooth.continuous.intervalIntegrable s 1)
    (profile_smooth.continuous.stronglyMeasurable.stronglyMeasurableAtFilter)
    profile_smooth.continuous.continuousAt
  convert h.const_mul (1/2:ℝ) using 1
  · rfl
  · ring

private theorem primitive_smooth : ContDiff ℝ ∞ primitive := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun s => (primitive_derivative s).differentiableAt,?_⟩
  rw [show deriv primitive = fun s => -(profile s)/2 from funext fun s => (primitive_derivative s).deriv]
  exact profile_smooth.neg.div_const 2

private theorem primitive_zero {s : ℝ} (hs : 1≤s) : primitive s=0 := by
  have h : (∫ u in s..1, profile u) = ∫ _ in s..1, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_comm,uIcc_of_le hs] at hu
    exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hu.1)
  simp [primitive,h]

theorem energy_smooth (d : ℕ) : ContDiff ℝ ∞ (@energy d) :=
  (contDiff_fst.norm_sq (𝕜 := ℝ)).add (contDiff_snd.norm_sq (𝕜 := ℝ))

private def rawKernel (d : ℕ) (z : Chart d) := profile (energy z)
private def rawPotential (d : ℕ) (z : Chart d) := primitive (energy z)

private theorem energy_ge_one {d : ℕ} {z : Chart d} (hz : 1≤‖z‖) : 1≤energy z := by
  change 1≤max ‖z.1‖ ‖z.2‖ at hz
  rcases le_max_iff.mp hz with h | h <;> unfold energy <;>
    nlinarith [sq_nonneg ‖z.1‖,sq_nonneg ‖z.2‖]

private theorem rawKernel_compact (d : ℕ) : HasCompactSupport (rawKernel d) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Chart d) 1)
  intro z hz
  by_contra hn
  rw [mem_closedBall_zero_iff] at hn
  exact hz (Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (energy_ge_one (le_of_not_ge hn))))

private def mass (d : ℕ) := ∫ z, rawKernel d z

private theorem mass_pos (d : ℕ) : 0<mass d := by
  apply ((profile_smooth.comp (energy_smooth d)).continuous).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (rawKernel_compact d) (fun z => Real.smoothTransition.nonneg _ ) (x := 0)
  simp [energy,profile,Real.smoothTransition.one]

/-- Normalized approximate identity and its compactly supported radial potential. -/
def kernel (d : ℕ) (z : Chart d) := (mass d)⁻¹ * rawKernel d z
def potential (d : ℕ) (z : Chart d) := (mass d)⁻¹ * rawPotential d z

theorem kernel_eq_of_energy {d : ℕ} {x y : Chart d} (h : energy x=energy y) : kernel d x=kernel d y :=
  congrArg (fun s => (mass d)⁻¹*profile s) h

theorem kernel_smooth (d : ℕ) : ContDiff ℝ ∞ (kernel d) :=
  contDiff_const.mul (profile_smooth.comp (energy_smooth d))
theorem potential_smooth (d : ℕ) : ContDiff ℝ ∞ (potential d) :=
  contDiff_const.mul (primitive_smooth.comp (energy_smooth d))

theorem kernel_compact (d : ℕ) : HasCompactSupport (kernel d) :=
  (rawKernel_compact d).mul_left (f := fun _ => (mass d)⁻¹)

theorem kernel_nonneg {d : ℕ} (z : Chart d) : 0≤kernel d z :=
  mul_nonneg (inv_nonneg.mpr (mass_pos d).le) (Real.smoothTransition.nonneg _)
theorem kernel_integral (d : ℕ) : (∫ z, kernel d z) = 1 := by
  simp only [kernel,integral_const_mul]
  exact inv_mul_cancel₀ (mass_pos d).ne'

theorem kernel_zero {d : ℕ} {z : Chart d} (hz : 1≤‖z‖) : kernel d z=0 := by
  simp [kernel,rawKernel,profile,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (energy_ge_one hz))]
theorem potential_zero {d : ℕ} {z : Chart d} (hz : 1≤‖z‖) : potential d z=0 := by
  simp [potential,rawPotential,primitive_zero (energy_ge_one hz)]

/-- Joint Euclidean pairing in the native product coordinates. -/
def dot {d : ℕ} (z v : Chart d) := inner ℝ z.1 v.1 + inner ℝ z.2 v.2

theorem potential_fderiv {d : ℕ} (z v : Chart d) :
    fderiv ℝ (potential d) z v = -(dot z v) * kernel d z := by
  have e := ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).norm_sq.add (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).norm_sq)
  have h := (((primitive_derivative (energy z)).comp_hasFDerivAt z e).const_mul (mass d)⁻¹).fderiv
  change fderiv ℝ (potential d) z = _ at h
  rw [h]
  simp [kernel,rawKernel,dot,ContinuousLinearMap.comp_apply,smul_eq_mul]
  ring

end ThermalCrystals.Ground.AxisBootstrap
