import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

/-! # Two-scale integration of the finite-volume count tail

The two-scale inequality of the direct count proof and its covering step.
The exponent of the moment is `k+1`. The inputs are the two-scale inequality
and its weighted error. Integrability is required separately at each volume.
The resulting bound is independent of any initial moment bound.
-/
noncomputable section
open MeasureTheory Set Filter

namespace ThermalCrystals.PhysicalBoundary

/-- The entropy tangent remains valid at a gate of probability zero. -/
theorem entropyTangent {p : ℝ} (hp : 0 ≤ p) (a : ℝ) :
    -(p * Real.log p) ≤ a*p + Real.exp (-a-1) := by
  rcases hp.eq_or_lt with rfl | hp
  · simp [le_of_lt (Real.exp_pos _)]
  have h := mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (-a-1-Real.log p)) hp.le
  rw [Real.exp_sub, Real.exp_log hp] at h
  rw [show p * (Real.exp (-a-1) / p) = Real.exp (-a-1) by field_simp] at h
  linarith


/-- One collar kernel has full-line integral `ℓ ∫ ψ` at every tag radius. Restriction
to the comparison interval and multiplication by a contraction can only decrease
the sum. Only tags meeting the outer count plateau enter. -/
theorem radiusStatisticBudget {ι : Type*} (active : Finset ι) (radius : ι → ℝ)
    {ψ : ℝ → ℝ} (hψ : Integrable ψ) (hψpos : ∀ t, 0 ≤ ψ t)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (J : Set ℝ) {D : ℝ → ℝ} (hD : IntegrableOn D J)
    (hbound : ∀ᵐ R ∂volume.restrict J, D R ≤ ∑ i ∈ active, ψ ((radius i - R) / ℓ)) :
    (∫ R in J, D R) ≤ active.card * (ℓ * ∫ t, ψ t) := by
  let F := fun (i : ι) (R : ℝ) => ψ ((radius i - R)/ℓ)
  have hi (i : ι) : Integrable (F i) := by
    have h := (hψ.comp_mul_left' (inv_ne_zero hℓ.ne')).comp_sub_left (radius i)
    simpa only [F, div_eq_mul_inv, mul_comm ℓ⁻¹] using h
  have he (i : ι) : (∫ R, F i R) = ℓ * ∫ t, ψ t := by
    change (∫ R, (fun x => ψ (x/ℓ)) (radius i - R)) = _
    rw [integral_sub_left_eq_self (fun x : ℝ => ψ (x/ℓ)) volume (radius i)]
    simp only [div_eq_mul_inv]
    rw [Measure.integral_comp_mul_right, inv_inv, abs_of_pos hℓ, smul_eq_mul]
  have hiSum : Integrable (fun R => ∑ i ∈ active, F i R) :=
    integrable_finsetSum _ fun i _ => hi i
  calc
    (∫ R in J, D R) ≤ ∫ R in J, ∑ i ∈ active, F i R :=
      integral_mono_ae hD hiSum.integrableOn hbound
    _ ≤ ∫ R, ∑ i ∈ active, F i R := setIntegral_le_integral hiSum
      (ae_of_all _ fun R => Finset.sum_nonneg fun i _ => hψpos _)
    _ = _ := by
      rw [integral_finsetSum _ fun i _ => hi i]
      simp [he, nsmul_eq_mul]

end ThermalCrystals.PhysicalBoundary
