module

public import Mathlib

/-!
# Norms of square-integrable functions and of square-summable families

The square of the norm in `L²` as an integral, in the three forms that are used (real integral,
lower integral of the real square, lower integral of the extended square), the Cauchy–Schwarz
inequality for lower integrals, and the same facts for `ℓ²`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace ThermalCrystals

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The product of two functions in `L⁴` is in `L²`. -/
instance holderTriple_four_four_two : ENNReal.HolderTriple 4 4 2 := by
  constructor
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_add]

/-- The extended square of a complex number is the square of its norm. -/
theorem enorm_sq_eq_ofReal (z : ℂ) : ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]

theorem enorm_ofReal_sq (w : ℝ) : ‖(w : ℂ)‖ₑ ^ 2 = ENNReal.ofReal (w ^ 2) := by
  rw [enorm_sq_eq_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs]

section Values

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The square of the norm of an `L²` function is the integral of the square. -/
theorem integral_norm_sq_Lp (f : Lp K 2 μ) : ∫ x, ‖f x‖ ^ 2 ∂μ = ‖f‖ ^ 2 := by
  calc
    _ = ∫ x, (inner ℂ (f x) (f x)).re ∂μ :=
      integral_congr_ae (.of_forall fun x => (inner_self_eq_norm_sq (𝕜 := ℂ) (f x)).symm)
    _ = (inner ℂ f f).re := integral_re (L2.integrable_inner (𝕜 := ℂ) f f)
    _ = _ := inner_self_eq_norm_sq (𝕜 := ℂ) f

end Values

theorem integrable_norm_sq_Lp (f : Lp ℂ 2 μ) : Integrable (fun x => ‖f x‖ ^ 2) μ :=
  (Lp.memLp f).integrable_norm_pow two_ne_zero

theorem lintegral_ofReal_norm_sq_Lp (f : Lp ℂ 2 μ) :
    (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ) = ENNReal.ofReal (‖f‖ ^ 2) := by
  rw [← integral_norm_sq_Lp f, ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq_Lp f)
    (ae_of_all _ fun _ => sq_nonneg _)]

theorem lintegral_enorm_sq_Lp (f : Lp ℂ 2 μ) :
    ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ = ENNReal.ofReal (‖f‖ ^ 2) := by
  simpa only [enorm_sq_eq_ofReal] using lintegral_ofReal_norm_sq_Lp f

theorem lintegral_enorm_sq_Lp_lt_top (f : Lp ℂ 2 μ) : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ < ∞ := by
  rw [lintegral_enorm_sq_Lp]
  exact ENNReal.ofReal_lt_top

theorem enorm_sq_Lp (f : Lp ℂ 2 μ) : ‖f‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  rw [lintegral_enorm_sq_Lp, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]

/-- The Cauchy–Schwarz inequality for lower integrals. -/
theorem lintegral_mul_sq_le {f g : α → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    (∫⁻ x, f x * g x ∂μ) ^ 2 ≤ (∫⁻ x, f x ^ 2 ∂μ) * ∫⁻ x, g x ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf hg
  simp only [Pi.mul_apply, ENNReal.rpow_two] at h
  calc (∫⁻ x, f x * g x ∂μ) ^ 2
      ≤ ((∫⁻ x, f x ^ 2 ∂μ) ^ (1 / (2 : ℝ)) * (∫⁻ x, g x ^ 2 ∂μ) ^ (1 / (2 : ℝ))) ^ 2 := by gcongr
    _ = _ := by
      rw [mul_pow, ← ENNReal.rpow_two, ← ENNReal.rpow_two, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      norm_num

section Families

variable {ι : Type*}

/-- The square of the norm of a square-summable family is the sum of the squares. -/
theorem hasSum_norm_sq_lp (x : lp (fun _ : ι => ℂ) 2) :
    HasSum (fun i => ‖x i‖ ^ 2) (‖x‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) x
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

/-- A bounded multiplier keeps a family square summable. -/
theorem memℓp_mul_of_bounded (m : ι → ℂ) {C : ℝ} (hm : ∀ i, ‖m i‖ ≤ C)
    (x : lp (fun _ : ι => ℂ) 2) : Memℓp (fun i => m i * x i) 2 := by
  refine Memℓp.mono ((lp.memℓp x).norm.const_mul C) fun i => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hm i) (norm_nonneg _)

end Families

/-- A real multiple of the identity has at most the norm of the factor. -/
theorem norm_smul_id_le {C : ℝ} (hC : 0 ≤ C) {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] : ‖C • ContinuousLinearMap.id ℝ H‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x => le_of_eq ?_
  simp [norm_smul, abs_of_nonneg hC]

/-- A rank-one operator `f ↦ ⟪v, f⟫ w` is compact. -/
theorem rankOne_compact {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (v w : H) :
    IsCompactOperator ((ContinuousLinearMap.toSpanSingleton ℂ w) ∘L (innerSL ℂ v)) := by
  have hid : IsCompactOperator (_root_.id : ℂ → ℂ) :=
    (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ) (E := ℂ)).mpr inferInstance
  exact (hid.clm_comp (ContinuousLinearMap.toSpanSingleton ℂ w)).comp_clm (innerSL ℂ v)

end ThermalCrystals
