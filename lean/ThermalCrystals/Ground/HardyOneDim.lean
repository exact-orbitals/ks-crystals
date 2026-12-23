module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A one-dimensional Hardy inequality for functions with values in a Hilbert space

If `g : ℝ → H` is continuously differentiable and vanishes on `[R, ∞)`, then for `β > 1`, `∫₀^∞
‖g‖² r^(β-2) ≤ (2 / (β - 1))² ∫₀^∞ ‖g'‖² r^β`. No condition is imposed at `0`. If the right side
is finite, so is the left side.

On `[ε, R]` the derivative of `‖g r‖² r^(β-1)` is at least `(β-1)/2 ‖g‖² r^(β-2) - 2/(β-1) ‖g'‖²
r^β`, by completing a square. Integration gives the bound, because the boundary terms have the
right sign.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace ThermalCrystals.Ground

/-- A bound for the lower integral over every `(ε, R)`, `0 < ε < R`, holds over `(0, R)`: the
sets `(R / (n + 2), R)` increase to `(0, R)`. -/
private theorem hardyOneDim_lintegral_Ioo_le {F : ℝ → ℝ≥0∞} {R : ℝ} {B : ℝ≥0∞} (hR : 0 < R)
    (h : ∀ ε, 0 < ε → ε < R → ∫⁻ r in Ioo ε R, F r ≤ B) : ∫⁻ r in Ioo 0 R, F r ≤ B := by
  have hU : Ioo (0 : ℝ) R = ⋃ n : ℕ, Ioo (R / ((n : ℝ) + 2)) R := by
    ext r
    simp only [mem_Ioo, mem_iUnion]
    constructor
    · rintro ⟨h0, hrR⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (R / r)
      rw [div_lt_iff₀ h0] at hn
      refine ⟨n, ?_, hrR⟩
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    · rintro ⟨n, hn, hrR⟩
      exact ⟨lt_trans (by positivity) hn, hrR⟩
  have hdir : Directed (· ⊆ ·) fun n : ℕ => Ioo (R / ((n : ℝ) + 2)) R := by
    refine directed_of_isDirected_le fun m n hmn => Ioo_subset_Ioo_left ?_
    have hm : (m : ℝ) ≤ n := by exact_mod_cast hmn
    exact div_le_div_of_nonneg_left hR.le (by positivity) (by linarith)
  rw [hU, setLIntegral_iUnion_of_directed _ hdir]
  refine iSup_le fun n => h _ (by positivity) (div_lt_self hR ?_)
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  linarith

/-- The lower integral of a nonnegative integrable real function over `(a, b)` is its interval
integral. -/
private theorem hardyOneDim_lintegral_ofReal {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntegrableOn f (Ioo a b)) (hf0 : ∀ r ∈ Ioo a b, 0 ≤ f r) :
    ∫⁻ r in Ioo a b, ENNReal.ofReal (f r) = ENNReal.ofReal (∫ r in a..b, f r) := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal hf (ae_restrict_of_forall_mem measurableSet_Ioo hf0)]

/-- **Weighted Hardy inequality** without a condition at `0`. If `g : ℝ → H` is continuously
differentiable and vanishes on `[R, ∞)`, then `∫₀^∞ ‖g r‖² r^(β-2) dr ≤ (2 / (β - 1))² ∫₀^∞ ‖g'
r‖² r^β dr`. With `β = n - 1` this is the radial part of Hardy's inequality in `n` dimensions. -/
theorem hardy_one_dim_weighted {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {g : ℝ → H} {β R : ℝ} (hβ : 1 < β) (hR : 0 < R) (hg : ContDiff ℝ 1 g)
    (hsupp : ∀ r, R ≤ r → g r = 0) :
    ∫⁻ r in Ioi 0, ENNReal.ofReal (‖g r‖ ^ 2 * r ^ (β - 2)) ≤
      ENNReal.ofReal ((2 / (β - 1)) ^ 2) *
        ∫⁻ r in Ioi 0, ENNReal.ofReal (‖deriv g r‖ ^ 2 * r ^ β) := by
  have hc : 0 < β - 1 := by linarith
  -- the left integrand vanishes on `[R, ∞)`
  have hlhs : ∫⁻ r in Ioi 0, ENNReal.ofReal (‖g r‖ ^ 2 * r ^ (β - 2)) =
      ∫⁻ r in Ioo 0 R, ENNReal.ofReal (‖g r‖ ^ 2 * r ^ (β - 2)) := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
    congr 1
    funext r
    by_cases hr : r < R
    · simp [indicator, hr]
    · simp [indicator, hr, hsupp r (not_lt.mp hr)]
  rw [hlhs]
  refine hardyOneDim_lintegral_Ioo_le hR fun ε hε hεR => ?_
  have hpos : ∀ r ∈ Icc ε R, 0 < r := fun r hr => lt_of_lt_of_le hε hr.1
  have hgc : Continuous g := hg.continuous
  have hdc : Continuous (deriv g) := hg.continuous_deriv_one
  have hrpow : ∀ p : ℝ, ContinuousOn (fun r : ℝ => r ^ p) (Icc ε R) := fun p =>
    continuousOn_id.rpow_const fun r hr => Or.inl (hpos r hr).ne'
  have hfint : IntegrableOn (fun r => ‖g r‖ ^ 2 * r ^ (β - 2)) (Icc ε R) :=
    ((hgc.norm.pow 2).continuousOn.mul (hrpow _)).integrableOn_Icc
  have hhint : IntegrableOn (fun r => ‖deriv g r‖ ^ 2 * r ^ β) (Icc ε R) :=
    ((hdc.norm.pow 2).continuousOn.mul (hrpow _)).integrableOn_Icc
  -- the one-sided fundamental theorem of calculus for `‖g r‖² r^(β-1)`
  have hcontG : ContinuousOn (fun r => ‖g r‖ ^ 2 * r ^ (β - 1)) (Icc ε R) :=
    (hgc.norm.pow 2).continuousOn.mul (hrpow _)
  have hderivG : ∀ r ∈ Ioo ε R, HasDerivWithinAt (fun r => ‖g r‖ ^ 2 * r ^ (β - 1))
      (2 * inner ℝ (g r) (deriv g r) * r ^ (β - 1) +
        ‖g r‖ ^ 2 * ((β - 1) * r ^ (β - 1 - 1))) (Ioi r) r := by
    intro r hr
    have hr0 : r ≠ 0 := (hpos r (Ioo_subset_Icc_self hr)).ne'
    exact (((hg.differentiable one_ne_zero r).hasDerivAt.norm_sq.mul
      (Real.hasDerivAt_rpow_const (Or.inl hr0))).hasDerivWithinAt)
  have hφint : IntegrableOn (fun r => (β - 1) / 2 * (‖g r‖ ^ 2 * r ^ (β - 2)) -
      2 / (β - 1) * (‖deriv g r‖ ^ 2 * r ^ β)) (Icc ε R) :=
    (hfint.const_mul _).sub (hhint.const_mul _)
  have hle : ∀ r ∈ Ioo ε R, (β - 1) / 2 * (‖g r‖ ^ 2 * r ^ (β - 2)) -
      2 / (β - 1) * (‖deriv g r‖ ^ 2 * r ^ β) ≤
      2 * inner ℝ (g r) (deriv g r) * r ^ (β - 1) +
        ‖g r‖ ^ 2 * ((β - 1) * r ^ (β - 1 - 1)) := by
    intro r hr
    have hr0 : 0 < r := hpos r (Ioo_subset_Icc_self hr)
    have hp : 0 < r ^ (β - 2) := Real.rpow_pos_of_pos hr0 _
    have e1 : r ^ (β - 1) = r ^ (β - 2) * r := by
      rw [← Real.rpow_add_one hr0.ne']
      congr 1
      ring
    have e2 : r ^ β = r ^ (β - 2) * r ^ 2 := by
      rw [← Real.rpow_add_natCast hr0.ne']
      congr 1
      push_cast
      ring
    have e3 : r ^ (β - 1 - 1) = r ^ (β - 2) := by
      congr 1
      ring
    rw [e1, e2, e3]
    have h1 := neg_le.mp (neg_le_of_abs_le (abs_real_inner_le_norm (g r) (deriv g r)))
    have h2 : 2 * inner ℝ (g r) (deriv g r) * (r ^ (β - 2) * r) +
        ‖g r‖ ^ 2 * ((β - 1) * r ^ (β - 2)) -
        ((β - 1) / 2 * (‖g r‖ ^ 2 * r ^ (β - 2)) -
          2 / (β - 1) * (‖deriv g r‖ ^ 2 * (r ^ (β - 2) * r ^ 2))) =
        r ^ (β - 2) / (β - 1) * (2 * ((β - 1) / 2 * ‖g r‖ - r * ‖deriv g r‖) ^ 2 +
          2 * (β - 1) * r * (inner ℝ (g r) (deriv g r) + ‖g r‖ * ‖deriv g r‖)) := by
      field_simp
      ring
    have h3 : 0 ≤ r ^ (β - 2) / (β - 1) *
        (2 * ((β - 1) / 2 * ‖g r‖ - r * ‖deriv g r‖) ^ 2 +
          2 * (β - 1) * r * (inner ℝ (g r) (deriv g r) + ‖g r‖ * ‖deriv g r‖)) := by
      have : 0 ≤ inner ℝ (g r) (deriv g r) + ‖g r‖ * ‖deriv g r‖ := by linarith
      positivity
    linarith
  have key := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hεR.le hcontG hderivG
    hφint hle
  have hI1 : IntervalIntegrable (fun r => ‖g r‖ ^ 2 * r ^ (β - 2)) volume ε R :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hεR.le).mpr hfint
  have hI2 : IntervalIntegrable (fun r => ‖deriv g r‖ ^ 2 * r ^ β) volume ε R :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hεR.le).mpr hhint
  rw [intervalIntegral.integral_sub (hI1.const_mul _) (hI2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hsupp R le_rfl, norm_zero] at key
  have hGε : 0 ≤ ‖g ε‖ ^ 2 * ε ^ (β - 1) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg hε.le _)
  have hreal : ∫ r in ε..R, ‖g r‖ ^ 2 * r ^ (β - 2) ≤
      (2 / (β - 1)) ^ 2 * ∫ r in ε..R, ‖deriv g r‖ ^ 2 * r ^ β := by
    have h5 : (β - 1) / 2 * ∫ r in ε..R, ‖g r‖ ^ 2 * r ^ (β - 2) ≤
        2 / (β - 1) * ∫ r in ε..R, ‖deriv g r‖ ^ 2 * r ^ β := by
      have h6 : (0 : ℝ) ^ 2 * R ^ (β - 1) = 0 := by simp
      linarith
    have h7 : (2 / (β - 1)) ^ 2 * ∫ r in ε..R, ‖deriv g r‖ ^ 2 * r ^ β =
        2 / (β - 1) * (2 / (β - 1) * ∫ r in ε..R, ‖deriv g r‖ ^ 2 * r ^ β) := by ring
    have h8 : ∫ r in ε..R, ‖g r‖ ^ 2 * r ^ (β - 2) =
        2 / (β - 1) * ((β - 1) / 2 * ∫ r in ε..R, ‖g r‖ ^ 2 * r ^ (β - 2)) := by
      field_simp
    rw [h7, h8]
    exact mul_le_mul_of_nonneg_left h5 (by positivity)
  -- back to lower integrals
  have hf0 : ∀ r ∈ Ioo ε R, 0 ≤ ‖g r‖ ^ 2 * r ^ (β - 2) := fun r hr =>
    mul_nonneg (by positivity) (Real.rpow_nonneg (hε.le.trans hr.1.le) _)
  have hh0 : ∀ r ∈ Ioo ε R, 0 ≤ ‖deriv g r‖ ^ 2 * r ^ β := fun r hr =>
    mul_nonneg (by positivity) (Real.rpow_nonneg (hε.le.trans hr.1.le) _)
  calc ∫⁻ r in Ioo ε R, ENNReal.ofReal (‖g r‖ ^ 2 * r ^ (β - 2))
      = ENNReal.ofReal (∫ r in ε..R, ‖g r‖ ^ 2 * r ^ (β - 2)) :=
        hardyOneDim_lintegral_ofReal hεR.le (hfint.mono_set Ioo_subset_Icc_self) hf0
    _ ≤ ENNReal.ofReal ((2 / (β - 1)) ^ 2 * ∫ r in ε..R, ‖deriv g r‖ ^ 2 * r ^ β) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal ((2 / (β - 1)) ^ 2) *
          ∫⁻ r in Ioo ε R, ENNReal.ofReal (‖deriv g r‖ ^ 2 * r ^ β) := by
        rw [ENNReal.ofReal_mul (by positivity),
          hardyOneDim_lintegral_ofReal hεR.le (hhint.mono_set Ioo_subset_Icc_self) hh0]
    _ ≤ ENNReal.ofReal ((2 / (β - 1)) ^ 2) *
          ∫⁻ r in Ioi 0, ENNReal.ofReal (‖deriv g r‖ ^ 2 * r ^ β) := by
        gcongr
        exact fun r hr => hε.trans hr.1

end ThermalCrystals.Ground
