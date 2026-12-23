module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Tactic

/-! A tangent bound for the entropy, and the average of a boundary weight over the radius of the
ball. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter

namespace ThermalCrystals.Interacting

/-- The tangent bound `-p log p ≤ a p + e^(-a-1)` for `p ≥ 0`. -/
theorem entropyTangent {p : ℝ} (hp : 0 ≤ p) (a : ℝ) :
    -(p * Real.log p) ≤ a*p + Real.exp (-a-1) := by
  rcases hp.eq_or_lt with rfl | hp
  · simp [le_of_lt (Real.exp_pos _)]
  have h := mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (-a-1-Real.log p)) hp.le
  rw [Real.exp_sub, Real.exp_log hp] at h
  rw [show p * (Real.exp (-a-1) / p) = Real.exp (-a-1) by field_simp] at h
  linarith

/-- If `D(R)` is at most the sum over the electrons of `ψ((|xᵢ| - R)/ℓ)`, then its integral over
the radii `R` is at most the number of electrons times `ℓ ∫ ψ`. -/
theorem integral_radius_statistic_le {ι : Type*} (active : Finset ι) (radius : ι → ℝ)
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

end ThermalCrystals.Interacting
