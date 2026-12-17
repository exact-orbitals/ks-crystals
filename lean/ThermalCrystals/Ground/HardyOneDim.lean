import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-dimensional Hilbert-valued Hardy inequalities

Two Hardy inequalities for functions of one real variable with values in a real inner product
space `H` (completeness of `H` is not used).

* `hardy_one_dim`: if `g` is continuous on `[0, R]`, vanishes at `0`, and has derivative `g'` on
  `(0, R)` with `‖g'‖²` integrable, then `∫₀ᴿ ‖g‖² / r² ≤ 4 ∫₀ᴿ ‖g'‖²`.
* `hardy_one_dim_weighted`: if `g` is `C¹` on `ℝ` and vanishes on `[R, ∞)`, then for `β > 1`
  `∫₀^∞ ‖g‖² r^(β-2) ≤ (2 / (β - 1))² ∫₀^∞ ‖g'‖² r^β`. Nothing is asked of `g` at `0`.

Both sides are lower Lebesgue integrals of `ENNReal.ofReal`, so the left side is not assumed
finite: its finiteness is part of the conclusion of `hardy_one_dim`.

Proof. On `[ε, R]` the real function `-‖g r‖² / r` (respectively `‖g r‖² r^(β-1)`) has a
derivative bounded below by `‖g‖² / (2 r²) - 2 ‖g'‖²` (respectively
`(β-1)/2 ‖g‖² r^(β-2) - 2/(β-1) ‖g'‖² r^β`); this is a completed square. The one-sided
fundamental theorem of calculus for a real function with an integrable lower bound of its
derivative (`intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le`) integrates the bound; no
measurability of `g'` is needed. In the first inequality the boundary term `‖g ε‖² / ε` is at
most `∫₀^ε ‖g'‖²`, by the same theorem applied to `r ↦ ⟪g r, g ε⟫`, and is absorbed in the right
side. In the second the boundary terms have the favourable sign. The sets `(ε, R)` exhaust
`(0, R)`.
-/

noncomputable section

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

section Boundary

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If `g` is continuous on `[0, ε]`, vanishes at `0` and has derivative `g'` on `(0, ε)` with
`‖g'‖²` integrable, then `‖g ε‖² ≤ ε ∫₀^ε ‖g'‖²`. -/
private theorem hardyOneDim_norm_sq_le {g g' : ℝ → H} {ε : ℝ} (hε : 0 < ε)
    (hcont : ContinuousOn g (Icc 0 ε)) (hg0 : g 0 = 0)
    (hderiv : ∀ r ∈ Ioo 0 ε, HasDerivAt g (g' r) r)
    (hg' : IntegrableOn (fun r => ‖g' r‖ ^ 2) (Icc 0 ε)) :
    ‖g ε‖ ^ 2 ≤ ε * ∫ r in (0 : ℝ)..ε, ‖g' r‖ ^ 2 := by
  have hcontφ : ContinuousOn (fun r => inner ℝ (g r) (g ε)) (Icc 0 ε) :=
    hcont.inner continuousOn_const
  have hderivφ : ∀ r ∈ Ioo 0 ε, HasDerivWithinAt (fun r => inner ℝ (g r) (g ε))
      (inner ℝ (g' r) (g ε)) (Ioi r) r := by
    intro r hr
    have := (hderiv r hr).inner ℝ (hasDerivAt_const r (g ε))
    simpa using this.hasDerivWithinAt
  have hψint : IntegrableOn (fun r => ε / 2 * ‖g' r‖ ^ 2 + ‖g ε‖ ^ 2 / (2 * ε)) (Icc 0 ε) :=
    (hg'.const_mul (ε / 2)).add (integrableOn_const (by simp))
  have hle : ∀ r ∈ Ioo 0 ε,
      inner ℝ (g' r) (g ε) ≤ ε / 2 * ‖g' r‖ ^ 2 + ‖g ε‖ ^ 2 / (2 * ε) := by
    intro r _
    have h1 := real_inner_le_norm (g' r) (g ε)
    have h2 : ε / 2 * ‖g' r‖ ^ 2 + ‖g ε‖ ^ 2 / (2 * ε) - ‖g' r‖ * ‖g ε‖ =
        (ε * ‖g' r‖ - ‖g ε‖) ^ 2 / (2 * ε) := by
      field_simp
      ring
    have h3 : 0 ≤ (ε * ‖g' r‖ - ‖g ε‖) ^ 2 / (2 * ε) := by positivity
    linarith
  have key := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hε.le hcontφ hderivφ
    hψint hle
  have hI : IntervalIntegrable (fun r => ‖g' r‖ ^ 2) volume 0 ε :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hε.le).mpr hg'
  have hcalc : ∫ r in (0 : ℝ)..ε, (ε / 2 * ‖g' r‖ ^ 2 + ‖g ε‖ ^ 2 / (2 * ε)) =
      ε / 2 * (∫ r in (0 : ℝ)..ε, ‖g' r‖ ^ 2) + ‖g ε‖ ^ 2 / 2 := by
    rw [intervalIntegral.integral_add (hI.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul]
    field_simp
  rw [hcalc, hg0, inner_zero_left, sub_zero, real_inner_self_eq_norm_sq] at key
  linarith

/-- The Hardy estimate on `[ε, R]` with its boundary term at `ε`. -/
private theorem hardyOneDim_core {g g' : ℝ → H} {ε R : ℝ} (hε : 0 < ε) (hεR : ε ≤ R)
    (hcont : ContinuousOn g (Icc ε R)) (hderiv : ∀ r ∈ Ioo ε R, HasDerivAt g (g' r) r)
    (hg' : IntegrableOn (fun r => ‖g' r‖ ^ 2) (Icc ε R)) :
    ∫ r in ε..R, ‖g r‖ ^ 2 / r ^ 2 ≤
      4 * (∫ r in ε..R, ‖g' r‖ ^ 2) + 2 * (‖g ε‖ ^ 2 / ε) := by
  have hpos : ∀ r ∈ Icc ε R, 0 < r := fun r hr => lt_of_lt_of_le hε hr.1
  have hcontG : ContinuousOn (fun r => -(‖g r‖ ^ 2 / r)) (Icc ε R) :=
    ((hcont.norm.pow 2).div continuousOn_id fun r hr => (hpos r hr).ne').neg
  have hderivG : ∀ r ∈ Ioo ε R, HasDerivWithinAt (fun r => -(‖g r‖ ^ 2 / r))
      (-((2 * inner ℝ (g r) (g' r) * r - ‖g r‖ ^ 2 * 1) / r ^ 2)) (Ioi r) r := by
    intro r hr
    have hr0 : r ≠ 0 := (hpos r (Ioo_subset_Icc_self hr)).ne'
    exact (((hderiv r hr).norm_sq.div (hasDerivAt_id r) hr0).neg).hasDerivWithinAt
  have hquot : IntegrableOn (fun r => ‖g r‖ ^ 2 / r ^ 2) (Icc ε R) :=
    ((hcont.norm.pow 2).div (continuousOn_id.pow 2) fun r hr =>
      pow_ne_zero 2 (hpos r hr).ne').integrableOn_Icc
  have hφint : IntegrableOn (fun r => 1 / 2 * (‖g r‖ ^ 2 / r ^ 2) - 2 * ‖g' r‖ ^ 2) (Icc ε R) :=
    (hquot.const_mul (1 / 2)).sub (hg'.const_mul 2)
  have hle : ∀ r ∈ Ioo ε R, 1 / 2 * (‖g r‖ ^ 2 / r ^ 2) - 2 * ‖g' r‖ ^ 2 ≤
      -((2 * inner ℝ (g r) (g' r) * r - ‖g r‖ ^ 2 * 1) / r ^ 2) := by
    intro r hr
    have hr0 : 0 < r := hpos r (Ioo_subset_Icc_self hr)
    have h1 := real_inner_le_norm (g r) (g' r)
    have h2 : -((2 * inner ℝ (g r) (g' r) * r - ‖g r‖ ^ 2 * 1) / r ^ 2) -
        (1 / 2 * (‖g r‖ ^ 2 / r ^ 2) - 2 * ‖g' r‖ ^ 2) =
        (1 / 2 * ‖g r‖ ^ 2 - 2 * inner ℝ (g r) (g' r) * r + 2 * r ^ 2 * ‖g' r‖ ^ 2) / r ^ 2 := by
      field_simp
      ring
    have h3 : 0 ≤ 1 / 2 * ‖g r‖ ^ 2 - 2 * inner ℝ (g r) (g' r) * r + 2 * r ^ 2 * ‖g' r‖ ^ 2 := by
      nlinarith [sq_nonneg (‖g r‖ - 2 * r * ‖g' r‖), mul_le_mul_of_nonneg_left h1 hr0.le]
    have h4 : 0 ≤ (1 / 2 * ‖g r‖ ^ 2 - 2 * inner ℝ (g r) (g' r) * r + 2 * r ^ 2 * ‖g' r‖ ^ 2) /
        r ^ 2 := div_nonneg h3 (by positivity)
    linarith
  have key := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hεR hcontG hderivG
    hφint hle
  have hI1 : IntervalIntegrable (fun r => ‖g r‖ ^ 2 / r ^ 2) volume ε R :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hεR).mpr hquot
  have hI2 : IntervalIntegrable (fun r => ‖g' r‖ ^ 2) volume ε R :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hεR).mpr hg'
  rw [intervalIntegral.integral_sub (hI1.const_mul _) (hI2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at key
  have hRnn : 0 ≤ ‖g R‖ ^ 2 / R := div_nonneg (by positivity) (hε.le.trans hεR)
  linarith

end Boundary

/-- **One-dimensional Hardy inequality.** Let `g : ℝ → H` be continuous on `[0, R]` with
`g 0 = 0`, and have derivative `g'` on `(0, R)` with `‖g'‖²` integrable there. Then
`∫₀ᴿ ‖g r‖² / r² dr ≤ 4 ∫₀ᴿ ‖g' r‖² dr`. -/
theorem hardy_one_dim {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {g g' : ℝ → H} {R : ℝ} (hR : 0 < R) (hcont : ContinuousOn g (Icc 0 R)) (hg0 : g 0 = 0)
    (hderiv : ∀ r ∈ Ioo 0 R, HasDerivAt g (g' r) r)
    (hg' : IntegrableOn (fun r => ‖g' r‖ ^ 2) (Ioo 0 R)) :
    ∫⁻ r in Ioo 0 R, ENNReal.ofReal (‖g r‖ ^ 2 / r ^ 2) ≤
      4 * ∫⁻ r in Ioo 0 R, ENNReal.ofReal (‖g' r‖ ^ 2) := by
  have hg'Icc : IntegrableOn (fun r => ‖g' r‖ ^ 2) (Icc 0 R) :=
    (integrableOn_Icc_iff_integrableOn_Ioo).mpr hg'
  have hrhs : 4 * ∫⁻ r in Ioo 0 R, ENNReal.ofReal (‖g' r‖ ^ 2) =
      ENNReal.ofReal (4 * ∫ r in (0 : ℝ)..R, ‖g' r‖ ^ 2) := by
    rw [hardyOneDim_lintegral_ofReal hR.le hg' fun r _ => by positivity,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  rw [hrhs]
  refine hardyOneDim_lintegral_Ioo_le hR fun ε hε hεR => ?_
  have hsub : Icc ε R ⊆ Icc 0 R := Icc_subset_Icc_left hε.le
  have hquot : IntegrableOn (fun r => ‖g r‖ ^ 2 / r ^ 2) (Icc ε R) :=
    (((hcont.mono hsub).norm.pow 2).div (continuousOn_id.pow 2) fun r hr =>
      pow_ne_zero 2 (lt_of_lt_of_le hε hr.1).ne').integrableOn_Icc
  rw [hardyOneDim_lintegral_ofReal hεR.le (hquot.mono_set Ioo_subset_Icc_self)
    fun r hr => div_nonneg (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hcore := hardyOneDim_core hε hεR.le (hcont.mono hsub)
    (fun r hr => hderiv r ⟨hε.trans hr.1, hr.2⟩) (hg'Icc.mono_set hsub)
  have hbdry := hardyOneDim_norm_sq_le hε (hcont.mono (Icc_subset_Icc_right hεR.le)) hg0
    (fun r hr => hderiv r ⟨hr.1, hr.2.trans hεR⟩)
    (hg'Icc.mono_set (Icc_subset_Icc_right hεR.le))
  have hI0 : IntervalIntegrable (fun r => ‖g' r‖ ^ 2) volume 0 ε :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hε.le).mpr
      (hg'Icc.mono_set (Icc_subset_Icc_right hεR.le))
  have hI1 : IntervalIntegrable (fun r => ‖g' r‖ ^ 2) volume ε R :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hεR.le).mpr (hg'Icc.mono_set hsub)
  have hadd := intervalIntegral.integral_add_adjacent_intervals hI0 hI1
  have hnn : 0 ≤ ∫ r in (0 : ℝ)..ε, ‖g' r‖ ^ 2 :=
    intervalIntegral.integral_nonneg hε.le fun r _ => by positivity
  have hdiv : ‖g ε‖ ^ 2 / ε ≤ ∫ r in (0 : ℝ)..ε, ‖g' r‖ ^ 2 := by
    rw [div_le_iff₀ hε]
    linarith
  linarith

/-- **Weighted (radial n-dimensional) Hardy inequality**, `β = n - 1 > 1`, no condition at `0`.
Let `g : ℝ → H` be `C¹` and vanish on `[R, ∞)`. Then
`∫₀^∞ ‖g r‖² r^(β-2) dr ≤ (2 / (β - 1))² ∫₀^∞ ‖g' r‖² r^β dr`. -/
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
