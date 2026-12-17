import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The wave smoother and its spectral filter (scalar part)

The time profile is `(1 - a²)⁶` on `[-1, 1]` and zero outside, divided by its mass
`waveProfileMass` so that it has integral one (`waveProfile`). The wave smoother is its cosine
transform `f(s) = ∫_{-1}^{1} p(a) cos (a s) da` (`waveSmoother`). The spectral filter is
`F(ρ) = f(τ / √ρ)` for `ρ > 0` and `F(ρ) = 0` for `ρ ≤ 0` (`waveFilter`). These are the scalar
bounds.

Proved here:

* `waveProfileMass_pos`: the mass is positive.
* `abs_one_sub_waveSmoother_le`: `|1 - f(s)| ≤ s² / 2`, from `1 - cos x ≤ x² / 2`.
* `waveSmoother_decay`: `|s|⁵ |f(s)| ≤ C` for all `s`. The polynomial `(1 - a²)⁶` and its first
  four derivatives vanish at `±1`, so five integrations by parts have no boundary terms and give
  `s⁵ ∫ (1 - a²)⁶ cos (a s) da = -∫ P⁽⁵⁾(a) sin (a s) da`.
* `continuous_waveFilter`, `continuous_waveFilter_div`: for `τ > 0` and `k ≤ 2` the function
  `ρ ↦ F(ρ) / ρᵏ` is continuous on all of `ℝ`. It is `0` for `ρ ≤ 0` (Lean's `0 / 0 = 0` at
  `ρ = 0`), and for `ρ > 0` it is at most `(C / τ⁵) (√ρ)^(5 - 2k)`, which tends to `0`.
* `waveFilter_div_bound`: `|F(ρ) / ρ| ≤ C / τ²` and `|F(ρ) / ρ²| ≤ C / τ⁴` for all `τ > 0` and all
  real `ρ`, with one constant `C`.
* `one_sub_waveFilter_mul_sqrt_le`: `|1 - F(ρ)| √ρ ≤ τ` for `τ > 0` and `ρ ≥ 0`.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace ThermalCrystals.Ground

/-- The mass `∫_{-1}^{1} (1 - a²)⁶ da` of the unnormalized time profile. -/
def waveProfileMass : ℝ := ∫ a in (-1 : ℝ)..1, (1 - a ^ 2) ^ 6

/-- The compact time profile `(1 - a²)⁶` on `[-1, 1]`, zero outside, normalized to integral
one. -/
def waveProfile (a : ℝ) : ℝ := if |a| ≤ 1 then (1 - a ^ 2) ^ 6 / waveProfileMass else 0

/-- The wave smoother `f(s) = ∫_{-1}^{1} p(a) cos (a s) da`, the cosine transform of the time
profile. -/
def waveSmoother (s : ℝ) : ℝ := ∫ a in (-1 : ℝ)..1, waveProfile a * Real.cos (a * s)

/-- The spectral filter `F(ρ) = f(τ / √ρ)` for `ρ > 0`, and `0` for `ρ ≤ 0`. -/
def waveFilter (τ ρ : ℝ) : ℝ := if 0 < ρ then waveSmoother (τ / Real.sqrt ρ) else 0

/-- The mass of the unnormalized profile is positive. -/
theorem waveProfileMass_pos : 0 < waveProfileMass := by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (Continuous.intervalIntegrable (by fun_prop) _ _) (fun x hx => ?_) (by norm_num)
  have h : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  positivity

/-! ### The normalized kernel on `[-1, 1]` -/

private theorem waveSmoother_eq (s : ℝ) :
    waveSmoother s =
      ∫ a in (-1 : ℝ)..1, (1 - a ^ 2) ^ 6 / waveProfileMass * Real.cos (a * s) := by
  refine intervalIntegral.integral_congr fun a ha => ?_
  rw [uIcc_of_le (by norm_num)] at ha
  simp only [waveProfile, ite_eq_left (abs_le.2 ha)]

private theorem waveKernel_nonneg (a : ℝ) : 0 ≤ (1 - a ^ 2) ^ 6 / waveProfileMass :=
  div_nonneg (by positivity) waveProfileMass_pos.le

private theorem integral_waveKernel :
    ∫ a in (-1 : ℝ)..1, (1 - a ^ 2) ^ 6 / waveProfileMass = 1 := by
  rw [intervalIntegral.integral_div]
  exact div_self waveProfileMass_pos.ne'

/-- The smoother is bounded by one. -/
theorem abs_waveSmoother_le_one (s : ℝ) : |waveSmoother s| ≤ 1 := by
  rw [waveSmoother_eq]
  calc |∫ a in (-1 : ℝ)..1, (1 - a ^ 2) ^ 6 / waveProfileMass * Real.cos (a * s)|
      ≤ ∫ a in (-1 : ℝ)..1, |(1 - a ^ 2) ^ 6 / waveProfileMass * Real.cos (a * s)| :=
        intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    _ ≤ ∫ a in (-1 : ℝ)..1, (1 - a ^ 2) ^ 6 / waveProfileMass := by
        refine intervalIntegral.integral_mono_on (by norm_num)
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _) fun a _ => ?_
        rw [abs_mul, abs_of_nonneg (waveKernel_nonneg a)]
        exact mul_le_of_le_one_right (waveKernel_nonneg a) (Real.abs_cos_le_one _)
    _ = 1 := integral_waveKernel

/-- The smoother is continuous. -/
theorem continuous_waveSmoother : Continuous waveSmoother := by
  have h : waveSmoother = fun s =>
      ∫ a in (-1 : ℝ)..1, (1 - a ^ 2) ^ 6 / waveProfileMass * Real.cos (a * s) :=
    funext waveSmoother_eq
  rw [h]
  have hc : Continuous (Function.uncurry fun s a : ℝ =>
      (1 - a ^ 2) ^ 6 / waveProfileMass * Real.cos (a * s)) := by
    simp only [Function.uncurry_def]
    fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc _ _

/-- The smoother is within `s² / 2` of one. -/
theorem abs_one_sub_waveSmoother_le (s : ℝ) : |1 - waveSmoother s| ≤ s ^ 2 / 2 := by
  have h1 : 1 - waveSmoother s =
      ∫ a in (-1 : ℝ)..1, (1 - a ^ 2) ^ 6 / waveProfileMass * (1 - Real.cos (a * s)) := by
    calc 1 - waveSmoother s
        = (∫ a in (-1 : ℝ)..1, (1 - a ^ 2) ^ 6 / waveProfileMass) -
            ∫ a in (-1 : ℝ)..1, (1 - a ^ 2) ^ 6 / waveProfileMass * Real.cos (a * s) := by
          rw [integral_waveKernel, waveSmoother_eq]
      _ = ∫ a in (-1 : ℝ)..1, ((1 - a ^ 2) ^ 6 / waveProfileMass -
            (1 - a ^ 2) ^ 6 / waveProfileMass * Real.cos (a * s)) :=
          (intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _)).symm
      _ = _ := intervalIntegral.integral_congr fun a _ => by ring
  have hnn : 0 ≤
      ∫ a in (-1 : ℝ)..1, (1 - a ^ 2) ^ 6 / waveProfileMass * (1 - Real.cos (a * s)) :=
    intervalIntegral.integral_nonneg (by norm_num) fun a _ =>
      mul_nonneg (waveKernel_nonneg a) (sub_nonneg.2 (Real.cos_le_one _))
  rw [h1, abs_of_nonneg hnn]
  calc ∫ a in (-1 : ℝ)..1, (1 - a ^ 2) ^ 6 / waveProfileMass * (1 - Real.cos (a * s))
      ≤ ∫ a in (-1 : ℝ)..1, (1 - a ^ 2) ^ 6 / waveProfileMass * (s ^ 2 / 2) := by
        refine intervalIntegral.integral_mono_on (by norm_num)
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _) fun a ha => ?_
        refine mul_le_mul_of_nonneg_left ?_ (waveKernel_nonneg a)
        have hc := Real.one_sub_sq_div_two_le_cos (x := a * s)
        have ha2 : a ^ 2 ≤ 1 := by nlinarith [ha.1, ha.2]
        have hmul : a ^ 2 * s ^ 2 ≤ 1 * s ^ 2 := mul_le_mul_of_nonneg_right ha2 (sq_nonneg s)
        rw [mul_pow] at hc
        linarith
    _ = s ^ 2 / 2 := by
        rw [intervalIntegral.integral_mul_const, integral_waveKernel, one_mul]

/-! ### Decay by five integrations by parts -/

private theorem wave_ibp_cos {g g' : ℝ → ℝ} (hg : ∀ a, HasDerivAt g (g' a) a)
    (hg' : Continuous g') (h1 : g 1 = 0) (hm1 : g (-1) = 0) (s : ℝ) :
    s * ∫ a in (-1 : ℝ)..1, g a * Real.cos (a * s) =
      -∫ a in (-1 : ℝ)..1, g' a * Real.sin (a * s) := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun a => (hg a).continuousAt
  have hd : ∀ a ∈ uIcc (-1 : ℝ) 1, HasDerivAt (fun a => g a * Real.sin (a * s))
      (g' a * Real.sin (a * s) + g a * (Real.cos (a * s) * s)) a := by
    intro a _
    have h2 : HasDerivAt (fun a : ℝ => a * s) s a := by
      simpa using (hasDerivAt_id a).mul_const s
    exact (hg a).mul h2.sin
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), h1, hm1] at hFTC
  have hmul : ∫ a in (-1 : ℝ)..1, g a * (Real.cos (a * s) * s) =
      s * ∫ a in (-1 : ℝ)..1, g a * Real.cos (a * s) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun a _ => by ring
  rw [hmul] at hFTC
  linarith

private theorem wave_ibp_sin {g g' : ℝ → ℝ} (hg : ∀ a, HasDerivAt g (g' a) a)
    (hg' : Continuous g') (h1 : g 1 = 0) (hm1 : g (-1) = 0) (s : ℝ) :
    s * ∫ a in (-1 : ℝ)..1, g a * Real.sin (a * s) =
      ∫ a in (-1 : ℝ)..1, g' a * Real.cos (a * s) := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun a => (hg a).continuousAt
  have hd : ∀ a ∈ uIcc (-1 : ℝ) 1, HasDerivAt (fun a => g a * Real.cos (a * s))
      (g' a * Real.cos (a * s) + g a * (-Real.sin (a * s) * s)) a := by
    intro a _
    have h2 : HasDerivAt (fun a : ℝ => a * s) s a := by
      simpa using (hasDerivAt_id a).mul_const s
    exact (hg a).mul h2.cos
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), h1, hm1] at hFTC
  have hmul : ∫ a in (-1 : ℝ)..1, g a * (-Real.sin (a * s) * s) =
      -(s * ∫ a in (-1 : ℝ)..1, g a * Real.sin (a * s)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun a _ => by ring
  rw [hmul] at hFTC
  linarith

private theorem hasDerivAt_one_sub_sq (a : ℝ) :
    HasDerivAt (fun a : ℝ => 1 - a ^ 2) (-(2 * a)) a := by
  simpa using (hasDerivAt_pow 2 a).const_sub 1

/-- Derivative of `(1 - a²)ⁿ⁺¹ r(a)`, with the factor `(1 - a²)ⁿ` kept in front. -/
private theorem hasDerivAt_wavePoly (n : ℕ) {r : ℝ → ℝ} {r' a : ℝ} (hr : HasDerivAt r r' a) :
    HasDerivAt (fun a : ℝ => (1 - a ^ 2) ^ (n + 1) * r a)
      ((1 - a ^ 2) ^ n * (-(2 * (n + 1) * a) * r a + (1 - a ^ 2) * r')) a := by
  have h := ((hasDerivAt_one_sub_sq a).fun_pow (n + 1)).mul hr
  convert h using 1
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  ring

/-- The fifth derivative of `(1 - a²)⁶`. -/
private def waveP5 (a : ℝ) : ℝ := (1 - a ^ 2) * (-95040 * a ^ 5 + 86400 * a ^ 3 - 14400 * a)

private theorem continuous_waveP5 : Continuous waveP5 := by
  unfold waveP5
  fun_prop

private theorem pow_five_mul_integral_wave (s : ℝ) :
    s ^ 5 * ∫ a in (-1 : ℝ)..1, (1 - a ^ 2) ^ 6 * Real.cos (a * s) =
      -∫ a in (-1 : ℝ)..1, waveP5 a * Real.sin (a * s) := by
  have d0 : ∀ a : ℝ, HasDerivAt (fun a : ℝ => (1 - a ^ 2) ^ 6)
      ((1 - a ^ 2) ^ 5 * (-12 * a)) a := by
    intro a
    have h := hasDerivAt_wavePoly 5 (hasDerivAt_const a (1 : ℝ))
    convert h using 1
    · funext x; ring
    · ring
  have d1 : ∀ a : ℝ, HasDerivAt (fun a : ℝ => (1 - a ^ 2) ^ 5 * (-12 * a))
      ((1 - a ^ 2) ^ 4 * (132 * a ^ 2 - 12)) a := by
    intro a
    have hr : HasDerivAt (fun a : ℝ => -12 * a) (-12) a := by
      simpa using (hasDerivAt_id a).const_mul (-12 : ℝ)
    convert hasDerivAt_wavePoly 4 hr using 1
    ring
  have d2 : ∀ a : ℝ, HasDerivAt (fun a : ℝ => (1 - a ^ 2) ^ 4 * (132 * a ^ 2 - 12))
      ((1 - a ^ 2) ^ 3 * (360 * a - 1320 * a ^ 3)) a := by
    intro a
    have hr : HasDerivAt (fun a : ℝ => 132 * a ^ 2 - 12) (264 * a) a := by
      convert ((hasDerivAt_pow 2 a).const_mul (132 : ℝ)).sub_const 12 using 1
      norm_num
      ring
    convert hasDerivAt_wavePoly 3 hr using 1
    ring
  have d3 : ∀ a : ℝ, HasDerivAt (fun a : ℝ => (1 - a ^ 2) ^ 3 * (360 * a - 1320 * a ^ 3))
      ((1 - a ^ 2) ^ 2 * (11880 * a ^ 4 - 6480 * a ^ 2 + 360)) a := by
    intro a
    have hr : HasDerivAt (fun a : ℝ => 360 * a - 1320 * a ^ 3) (360 - 3960 * a ^ 2) a := by
      convert ((hasDerivAt_id' a).const_mul (360 : ℝ)).fun_sub
        ((hasDerivAt_pow 3 a).const_mul (1320 : ℝ)) using 1
      norm_num
      ring
    convert hasDerivAt_wavePoly 2 hr using 1
    ring
  have d4 : ∀ a : ℝ,
      HasDerivAt (fun a : ℝ => (1 - a ^ 2) ^ 2 * (11880 * a ^ 4 - 6480 * a ^ 2 + 360))
        (waveP5 a) a := by
    intro a
    have hr : HasDerivAt (fun a : ℝ => 11880 * a ^ 4 - 6480 * a ^ 2 + 360)
        (47520 * a ^ 3 - 12960 * a) a := by
      convert (((hasDerivAt_pow 4 a).const_mul (11880 : ℝ)).fun_sub
        ((hasDerivAt_pow 2 a).const_mul (6480 : ℝ))).add_const 360 using 1
      norm_num
      ring
    convert hasDerivAt_wavePoly 1 hr using 1
    unfold waveP5
    ring
  have e1 := wave_ibp_cos d0 (by fun_prop) (by norm_num) (by norm_num) s
  have e2 := wave_ibp_sin d1 (by fun_prop) (by norm_num) (by norm_num) s
  have e3 := wave_ibp_cos d2 (by fun_prop) (by norm_num) (by norm_num) s
  have e4 := wave_ibp_sin d3 (by fun_prop) (by norm_num) (by norm_num) s
  have e5 := wave_ibp_cos d4 continuous_waveP5 (by norm_num) (by norm_num) s
  linear_combination s ^ 4 * e1 - s ^ 3 * e2 - s ^ 2 * e3 + s * e4 + e5

/-- The smoother decays like `|s|⁻⁵`: five integrations by parts, with no boundary terms because
the profile vanishes to order six at `±1`. -/
theorem waveSmoother_decay : ∃ C, 0 ≤ C ∧ ∀ s, |s| ^ 5 * |waveSmoother s| ≤ C := by
  refine ⟨(∫ a in (-1 : ℝ)..1, |waveP5 a|) / waveProfileMass,
    div_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun a _ => abs_nonneg _)
      waveProfileMass_pos.le, fun s => ?_⟩
  have h1 : waveSmoother s =
      (∫ a in (-1 : ℝ)..1, (1 - a ^ 2) ^ 6 * Real.cos (a * s)) / waveProfileMass := by
    rw [waveSmoother_eq, ← intervalIntegral.integral_div]
    exact intervalIntegral.integral_congr fun a _ => by ring
  rw [h1, abs_div, abs_of_pos waveProfileMass_pos, ← abs_pow, ← mul_div_assoc, ← abs_mul,
    pow_five_mul_integral_wave, abs_neg]
  refine div_le_div_of_nonneg_right ?_ waveProfileMass_pos.le
  calc |∫ a in (-1 : ℝ)..1, waveP5 a * Real.sin (a * s)|
      ≤ ∫ a in (-1 : ℝ)..1, |waveP5 a * Real.sin (a * s)| :=
        intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    _ ≤ ∫ a in (-1 : ℝ)..1, |waveP5 a| := by
        have hc := continuous_waveP5
        refine intervalIntegral.integral_mono_on (by norm_num)
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _) fun a _ => ?_
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

/-! ### The spectral filter -/

private theorem waveFilter_of_pos (τ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    waveFilter τ ρ = waveSmoother (τ / Real.sqrt ρ) := ite_eq_left hρ

private theorem waveFilter_of_nonpos (τ : ℝ) {ρ : ℝ} (hρ : ρ ≤ 0) : waveFilter τ ρ = 0 :=
  ite_eq_right (not_lt.2 hρ)

/-- With `r = √ρ` and `k ≤ 2`, `|F(ρ) / ρᵏ| ≤ (C / τ⁵) r^(5 - 2k)` for every real `ρ`, where `C`
is a decay constant of the smoother. -/
private theorem abs_waveFilter_div_le {C : ℝ} (hC : 0 ≤ C)
    (hdec : ∀ s, |s| ^ 5 * |waveSmoother s| ≤ C) {τ : ℝ} (hτ : 0 < τ) {k : ℕ} (hk : k ≤ 2)
    (ρ : ℝ) : |waveFilter τ ρ / ρ ^ k| ≤ C / τ ^ 5 * Real.sqrt ρ ^ (5 - 2 * k) := by
  rcases le_or_gt ρ 0 with hρ | hρ
  · rw [waveFilter_of_nonpos τ hρ, zero_div, abs_zero]
    positivity
  · have hr : 0 < Real.sqrt ρ := Real.sqrt_pos.2 hρ
    have hρr : ρ ^ k = Real.sqrt ρ ^ (2 * k) := by rw [pow_mul, Real.sq_sqrt hρ.le]
    have hs := hdec (τ / Real.sqrt ρ)
    rw [abs_of_pos (div_pos hτ hr), div_pow] at hs
    have hsplit : Real.sqrt ρ ^ 5 = Real.sqrt ρ ^ (5 - 2 * k) * Real.sqrt ρ ^ (2 * k) := by
      rw [← pow_add]
      congr 1
      omega
    rw [waveFilter_of_pos τ hρ, abs_div, abs_pow, abs_of_pos hρ, hρr,
      div_le_iff₀ (by positivity)]
    calc |waveSmoother (τ / Real.sqrt ρ)|
        = τ ^ 5 / Real.sqrt ρ ^ 5 * |waveSmoother (τ / Real.sqrt ρ)| *
            (Real.sqrt ρ ^ 5 / τ ^ 5) := by
          field_simp
      _ ≤ C * (Real.sqrt ρ ^ 5 / τ ^ 5) := by gcongr
      _ = C / τ ^ 5 * Real.sqrt ρ ^ (5 - 2 * k) * Real.sqrt ρ ^ (2 * k) := by
          rw [hsplit]
          ring

private theorem continuous_waveFilter_div_aux {τ : ℝ} (hτ : 0 < τ) {k : ℕ} (hk : k ≤ 2) :
    Continuous fun ρ => waveFilter τ ρ / ρ ^ k := by
  obtain ⟨C, hC, hdec⟩ := waveSmoother_decay
  rw [continuous_iff_continuousAt]
  intro ρ
  rcases lt_trichotomy ρ 0 with hρ | rfl | hρ
  · have h : (fun ρ => waveFilter τ ρ / ρ ^ k) =ᶠ[𝓝 ρ] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hρ] with x hx
      rw [waveFilter_of_nonpos τ (le_of_lt hx), zero_div]
    exact continuousAt_const.congr h.symm
  · rw [ContinuousAt, waveFilter_of_nonpos τ le_rfl, zero_div]
    refine squeeze_zero_norm (fun ρ => abs_waveFilter_div_le hC hdec hτ hk ρ) ?_
    have h : Tendsto (fun ρ : ℝ => C / τ ^ 5 * Real.sqrt ρ ^ (5 - 2 * k)) (𝓝 0)
        (𝓝 (C / τ ^ 5 * Real.sqrt 0 ^ (5 - 2 * k))) :=
      Continuous.tendsto (by fun_prop) 0
    have hne : 5 - 2 * k ≠ 0 := by omega
    simpa [hne] using h
  · have h : (fun ρ => waveFilter τ ρ / ρ ^ k) =ᶠ[𝓝 ρ]
        fun ρ => waveSmoother (τ / Real.sqrt ρ) / ρ ^ k := by
      filter_upwards [Ioi_mem_nhds hρ] with x hx
      rw [waveFilter_of_pos τ hx]
    refine ContinuousAt.congr ?_ h.symm
    have hsq : Real.sqrt ρ ≠ 0 := (Real.sqrt_pos.2 hρ).ne'
    exact (continuous_waveSmoother.continuousAt.comp
      (continuousAt_const.div Real.continuous_sqrt.continuousAt hsq)).div
      (continuousAt_id.pow k) (pow_ne_zero k hρ.ne')

/-- The filter is continuous on all of `ℝ`; it vanishes for `ρ ≤ 0`. -/
theorem continuous_waveFilter {τ : ℝ} (hτ : 0 < τ) : Continuous (waveFilter τ) := by
  simpa using continuous_waveFilter_div_aux hτ (k := 0) (by norm_num)

/-- `F`, `F / ρ` and `F / ρ²` are continuous on all of `ℝ`, with value `0` for `ρ ≤ 0`. -/
theorem continuous_waveFilter_div {τ : ℝ} (hτ : 0 < τ) (k : ℕ) (hk : k ≤ 2) :
    Continuous fun ρ => waveFilter τ ρ / ρ ^ k :=
  continuous_waveFilter_div_aux hτ hk

private theorem pow_mul_abs_waveSmoother_le {C : ℝ}
    (hdec : ∀ s, |s| ^ 5 * |waveSmoother s| ≤ C) {n : ℕ} (hn : n ≤ 5) (s : ℝ) :
    |s| ^ n * |waveSmoother s| ≤ 1 + C := by
  have hC : 0 ≤ C := le_trans (by positivity) (hdec 0)
  rcases le_total |s| 1 with h | h
  · have h1 : |s| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg s) h
    have h2 : |s| ^ n * |waveSmoother s| ≤ 1 * 1 :=
      mul_le_mul h1 (abs_waveSmoother_le_one s) (abs_nonneg _) zero_le_one
    linarith
  · have h1 : |s| ^ n ≤ |s| ^ 5 := pow_le_pow_right₀ h hn
    have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (waveSmoother s))
    linarith [hdec s]

private theorem abs_waveFilter_div_pow_le {C : ℝ}
    (hdec : ∀ s, |s| ^ 5 * |waveSmoother s| ≤ C) {τ : ℝ} (hτ : 0 < τ) {n : ℕ}
    (hn : 2 * n ≤ 5) (ρ : ℝ) : |waveFilter τ ρ / ρ ^ n| ≤ (1 + C) / τ ^ (2 * n) := by
  have hC : 0 ≤ C := le_trans (by positivity) (hdec 0)
  rcases le_or_gt ρ 0 with hρ | hρ
  · rw [waveFilter_of_nonpos τ hρ, zero_div, abs_zero]
    positivity
  · have hr : 0 < Real.sqrt ρ := Real.sqrt_pos.2 hρ
    have hρr : ρ ^ n = Real.sqrt ρ ^ (2 * n) := by rw [pow_mul, Real.sq_sqrt hρ.le]
    have hs := pow_mul_abs_waveSmoother_le hdec hn (τ / Real.sqrt ρ)
    rw [abs_of_pos (div_pos hτ hr), div_pow] at hs
    rw [waveFilter_of_pos τ hρ, abs_div, abs_pow, abs_of_pos hρ, hρr,
      le_div_iff₀ (by positivity)]
    calc |waveSmoother (τ / Real.sqrt ρ)| / Real.sqrt ρ ^ (2 * n) * τ ^ (2 * n)
        = τ ^ (2 * n) / Real.sqrt ρ ^ (2 * n) * |waveSmoother (τ / Real.sqrt ρ)| := by ring
      _ ≤ 1 + C := hs

/-- `F / ρ` and `F / ρ²` are bounded by `C / τ²` and `C / τ⁴`, for all real `ρ`. -/
theorem waveFilter_div_bound : ∃ C, 0 ≤ C ∧ ∀ τ > (0 : ℝ), ∀ ρ,
    |waveFilter τ ρ / ρ| ≤ C / τ ^ 2 ∧ |waveFilter τ ρ / ρ ^ 2| ≤ C / τ ^ 4 := by
  obtain ⟨C, hC, hdec⟩ := waveSmoother_decay
  refine ⟨1 + C, by positivity, fun τ hτ ρ => ⟨?_, ?_⟩⟩
  · simpa using abs_waveFilter_div_pow_le hdec hτ (n := 1) (by norm_num) ρ
  · simpa using abs_waveFilter_div_pow_le hdec hτ (n := 2) (by norm_num) ρ

/-- The filter is within `τ / √ρ` of one: `|1 - F(ρ)| √ρ ≤ τ` for `ρ ≥ 0`. -/
theorem one_sub_waveFilter_mul_sqrt_le {τ ρ : ℝ} (hτ : 0 < τ) (hρ : 0 ≤ ρ) :
    |1 - waveFilter τ ρ| * Real.sqrt ρ ≤ τ := by
  rcases hρ.eq_or_lt with rfl | hρ
  · simpa using hτ.le
  · have hr : 0 < Real.sqrt ρ := Real.sqrt_pos.2 hρ
    have hs : 0 < τ / Real.sqrt ρ := div_pos hτ hr
    have key : |1 - waveSmoother (τ / Real.sqrt ρ)| ≤ τ / Real.sqrt ρ := by
      rcases le_total (τ / Real.sqrt ρ) 2 with h | h
      · have h1 := abs_one_sub_waveSmoother_le (τ / Real.sqrt ρ)
        nlinarith
      · have h1 := abs_waveSmoother_le_one (τ / Real.sqrt ρ)
        have h2 := abs_sub (1 : ℝ) (waveSmoother (τ / Real.sqrt ρ))
        rw [abs_one] at h2
        linarith
    rw [waveFilter_of_pos τ hρ]
    calc |1 - waveSmoother (τ / Real.sqrt ρ)| * Real.sqrt ρ
        ≤ τ / Real.sqrt ρ * Real.sqrt ρ := mul_le_mul_of_nonneg_right key hr.le
      _ = τ := div_mul_cancel₀ τ hr.ne'

end ThermalCrystals.Ground
