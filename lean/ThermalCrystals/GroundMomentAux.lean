import ThermalCrystals.GroundMoserIteration

/-! Conversion of signed cubic steps into norm recurrences, and recombination
of positive and inverse weights for a single regularized ground. -/
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace ThermalCrystals.Moser

theorem smallPower_tendsto_zero : Tendsto smallPower atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/3) (by norm_num : (1:ℝ)/3<1)
  have h' := h.const_mul (2/3:ℝ)
  simpa only [mul_zero] using h'.congr (fun k => by
    dsimp only [smallPower]; rw [div_pow,one_pow,pow_succ]; ring)

theorem inverse_power_integral (z : Cell → ℝ) (hz : ∀ᵐ x ∂μcell, 0 < z x) (s : ℝ) :
    (∫ x, (z x)⁻¹^s ∂μcell) = ∫ x, z x^(-s) ∂μcell := by
  apply integral_congr_ae
  filter_upwards [hz] with x hx
  rw [Real.inv_rpow hx.le,Real.rpow_neg hx.le]

/-- A signed small-moment product and a forward L² normalization step
bound the initial inverse norm. The constants do not contain the pointwise
upper/lower bounds of the regularized function. -/
theorem inverse_momentRoot_of_product {z : Cell → ℝ} (hz : ∀ᵐ x ∂μcell, 0 < z x)
    {b F J : ℝ} (hb : 0 < b) (hF : 0 ≤ F)
    (hprod : (∫ x, z x^b ∂μcell)*(∫ x, z x^(-b) ∂μcell) ≤ J)
    (hseed : 1 ≤ F*momentRoot z b) :
    momentRoot (fun x => (z x)⁻¹) b ≤ F*J^(1/b) := by
  have hZ (r : ℝ) : 0 ≤ ∫ x, z x^r ∂μcell :=
    integral_nonneg_of_ae (hz.mono fun x hx => Real.rpow_nonneg hx.le _)
  have h := Real.rpow_le_rpow (mul_nonneg (hZ _) (hZ _)) hprod (by positivity : 0 ≤ 1/b)
  rw [Real.mul_rpow (hZ _) (hZ _)] at h
  have hi : momentRoot (fun x => (z x)⁻¹) b = (∫ x, z x^(-b) ∂μcell)^(1/b) := by
    unfold momentRoot; rw [inverse_power_integral z hz]
  rw [hi]
  have hn := Real.rpow_nonneg (hZ (-b)) (1/b)
  calc
    _ ≤ (F*momentRoot z b)*(∫ x, z x^(-b) ∂μcell)^(1/b) :=
      le_mul_of_one_le_left hn hseed
    _ = F*((∫ x, z x^b ∂μcell)^(1/b)*(∫ x, z x^(-b) ∂μcell)^(1/b)) := by
      rw [momentRoot]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h hF

end ThermalCrystals.Moser
