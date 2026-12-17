import Batteries.Tactic.OpenPrivate
import ThermalCrystals.Ground.FrequencyBootstrap

/-!
# The frequency bootstrap with a bound fixed in advance

This file proves `frequency_bootstrap_uniform`, a frequency bootstrap whose bound is uniform
along a sequence: the bound depends only on the constants `C`, `γ`, `A` of the
hypotheses and on a bound `B` for `|z 0|`.

The only data of the functions that enter the constants are `|z 0|` and `Y 0`. The first is at
most `B` by hypothesis. The second lies in
`[0, A]`, by the growth hypothesis and the sign hypothesis at `t = 0`. The same evaluation gives
`0 ≤ A`, and `|z 0| ≤ B` gives `0 ≤ B`, so no sign hypothesis on `A` or `B` is needed. No lower
bound on `z` is used.

Each step is stated with its constant before the functions:

* `Y_growth_step_uniform`: from `Y t ≤ A exp (a t)` to `Y t ≤ A' exp ((γ a - 2) t)` when
  `γ a - 2 > 0`;
* `Y_quadratic_uniform`: from `Y t ≤ A exp (a t)` to `Y t ≤ A' (1 + t)²` when `γ a - 2 ≤ 0`;
* `z_bounded_uniform`: from `Y t ≤ A (1 + t)²` to `z t ≤ Z`.

The integrating-factor estimate, the exponent recursion and its termination are the private
lemmas of `FrequencyBootstrap.lean`, reused unchanged.
-/

noncomputable section

open MeasureTheory

namespace ThermalCrystals.Ground

open private integral_exp_mul_real z_le_integral_of_rpow_bound rpow_bound_of_Y_growth
  bootstrapExponent exists_bootstrapExponent_nonpos from
  ThermalCrystals.Ground.FrequencyBootstrap

/-- The bound on `z` given by the integrating factor when `Y t ≤ A exp (a t)`, with `|z 0|`
replaced by its bound `B`. -/
private lemma z_le_of_Y_growth
    (z Y z' : ℝ → ℝ) (C γ a A B : ℝ) (hC : 0 ≤ C) (hγ : 0 ≤ γ) (ha : 0 < a)
    (hz : ∀ t, HasDerivAt z (z' t) t)
    (hYnonneg : ∀ t ≥ 0, 0 ≤ Y t)
    (hzineq : ∀ t ≥ 0, z' t ≤ C * Real.exp (-t) * z t + C * Real.exp (-t) +
      C * Real.exp (-2 * t) * (1 + t + Y t) ^ γ)
    (hYa : ∀ t ≥ 0, Y t ≤ A * Real.exp (a * t)) (hz0 : |z 0| ≤ B) :
    ∀ t ≥ 0, z t ≤ Real.exp C * B + Real.exp C * C *
      (1 + (A + 1 + a⁻¹) ^ γ * ∫ s in 0..t, Real.exp ((γ * a - 2) * s)) := by
  have hA : 0 ≤ A := by simpa using (hYnonneg 0 le_rfl).trans (hYa 0 le_rfl)
  have hW0 : 0 ≤ (A + 1 + a⁻¹) ^ γ := Real.rpow_nonneg (by positivity) _
  intro t ht
  have h := z_le_integral_of_rpow_bound z Y z' C γ ((A + 1 + a⁻¹) ^ γ) (γ * a) hC hW0 hz hzineq
    (rpow_bound_of_Y_growth Y a A γ ha hA hγ hYnonneg hYa) t ht
  have hDz : Real.exp C * |z 0| ≤ Real.exp C * B :=
    mul_le_mul_of_nonneg_left hz0 (Real.exp_pos C).le
  linarith

/-- **One bootstrap step, positive exponent.** The new constant `A'` depends on
`C`, `γ`, `a`, `A`, `B` only. -/
private lemma Y_growth_step_uniform (C γ a A B : ℝ) (hC : 0 ≤ C) (hγ : 0 ≤ γ) (ha : 0 < a)
    (hb : 0 < γ * a - 2) :
    ∃ A' : ℝ, ∀ z Y z' : ℝ → ℝ, (∀ t, HasDerivAt z (z' t) t) →
      (∀ t, HasDerivAt Y (z t - 3) t) → (∀ t ≥ 0, 0 ≤ Y t) →
      (∀ t ≥ 0, z' t ≤ C * Real.exp (-t) * z t + C * Real.exp (-t) +
        C * Real.exp (-2 * t) * (1 + t + Y t) ^ γ) →
      (∀ t ≥ 0, Y t ≤ A * Real.exp (a * t)) → |z 0| ≤ B →
      ∀ t ≥ 0, Y t ≤ A' * Real.exp ((γ * a - 2) * t) := by
  let b : ℝ := γ * a - 2
  let W : ℝ := (A + 1 + a⁻¹) ^ γ
  let D : ℝ := Real.exp C
  let K0 : ℝ := D * B + D * C
  let K1 : ℝ := D * C * W / b
  refine ⟨A + (K0 + K1) / b, fun z Y z' hz hY hYnonneg hzineq hYa hz0 t ht => ?_⟩
  have hY0 : Y 0 ≤ A := by simpa using hYa 0 le_rfl
  have hA : 0 ≤ A := (hYnonneg 0 le_rfl).trans hY0
  have hB : 0 ≤ B := (abs_nonneg _).trans hz0
  have hW0 : 0 ≤ W := Real.rpow_nonneg (by positivity) _
  have hD : 0 < D := Real.exp_pos C
  have hK0 : 0 ≤ K0 := by dsimp [K0]; positivity
  have hK1 : 0 ≤ K1 := div_nonneg (by positivity) hb.le
  have hzbound : ∀ s ≥ 0, z s ≤ K0 + K1 * Real.exp (b * s) := by
    intro s hs
    have h := z_le_of_Y_growth z Y z' C γ a A B hC hγ ha hz hYnonneg hzineq hYa hz0 s hs
    have hJ : (∫ u in 0..s, Real.exp (b * u)) ≤ Real.exp (b * s) / b := by
      rw [integral_exp_mul_real b s hb.ne']
      exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (b * s)]) hb.le
    have hDCW : 0 ≤ D * C * W := by positivity
    calc
      z s ≤ D * B + D * C * (1 + W * ∫ u in 0..s, Real.exp (b * u)) := h
      _ ≤ D * B + D * C * (1 + W * (Real.exp (b * s) / b)) := by
        nlinarith [mul_le_mul_of_nonneg_left hJ hDCW]
      _ = K0 + K1 * Real.exp (b * s) := by
        dsimp [K0, K1]
        ring
  have hzcont : Continuous z := continuous_iff_continuousAt.2 fun t => (hz t).continuousAt
  have hYint : (∫ s in 0..t, (z s - 3)) = Y t - Y 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hY s)
      (Continuous.intervalIntegrable (μ := volume) (hzcont.sub continuous_const) 0 t)
  have hint : (∫ s in 0..t, (z s - 3)) ≤
      K0 * t + K1 * (Real.exp (b * t) - 1) / b := by
    calc
      (∫ s in 0..t, (z s - 3)) ≤ ∫ s in 0..t, (K0 + K1 * Real.exp (b * s)) := by
        apply intervalIntegral.integral_mono_on ht
        · exact Continuous.intervalIntegrable (μ := volume) (hzcont.sub continuous_const) 0 t
        · exact Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 t
        · intro s hs
          linarith [hzbound s hs.1]
      _ = K0 * t + K1 * (Real.exp (b * t) - 1) / b := by
        rw [intervalIntegral.integral_add
          (Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 t)
          (Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 t),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
          integral_exp_mul_real b t hb.ne']
        simp only [smul_eq_mul, sub_zero]
        ring
  have htbound : t ≤ Real.exp (b * t) / b := by
    have h := Real.add_one_le_exp (b * t)
    have hbt : b * t ≤ Real.exp (b * t) := by linarith
    exact (le_div_iff₀ hb).2 (by simpa [mul_comm] using hbt)
  have hK0t : K0 * t ≤ K0 / b * Real.exp (b * t) := by
    calc
      K0 * t ≤ K0 * (Real.exp (b * t) / b) := mul_le_mul_of_nonneg_left htbound hK0
      _ = K0 / b * Real.exp (b * t) := by ring
  have hK1t : K1 * (Real.exp (b * t) - 1) / b ≤ K1 / b * Real.exp (b * t) := by
    calc
      K1 * (Real.exp (b * t) - 1) / b ≤ K1 * Real.exp (b * t) / b := by
        apply div_le_div_of_nonneg_right _ hb.le
        nlinarith [Real.exp_pos (b * t), hK1]
      _ = K1 / b * Real.exp (b * t) := by ring
  have hExp1 : 1 ≤ Real.exp (b * t) := Real.one_le_exp_iff.2 (mul_nonneg hb.le ht)
  have hAexp : A ≤ A * Real.exp (b * t) := by nlinarith
  calc
    Y t = Y 0 + ∫ s in 0..t, (z s - 3) := by linarith
    _ ≤ A + (K0 * t + K1 * (Real.exp (b * t) - 1) / b) := add_le_add hY0 hint
    _ ≤ A * Real.exp (b * t) +
        (K0 / b * Real.exp (b * t) + K1 / b * Real.exp (b * t)) := by linarith
    _ = (A + (K0 + K1) / b) * Real.exp (b * t) := by ring

/-- **Last growth step, nonpositive exponent.** The new constant `A'` depends on
`C`, `γ`, `a`, `A`, `B` only. -/
private lemma Y_quadratic_uniform (C γ a A B : ℝ) (hC : 0 ≤ C) (hγ : 0 ≤ γ) (ha : 0 < a)
    (hb : γ * a - 2 ≤ 0) :
    ∃ A' : ℝ, ∀ z Y z' : ℝ → ℝ, (∀ t, HasDerivAt z (z' t) t) →
      (∀ t, HasDerivAt Y (z t - 3) t) → (∀ t ≥ 0, 0 ≤ Y t) →
      (∀ t ≥ 0, z' t ≤ C * Real.exp (-t) * z t + C * Real.exp (-t) +
        C * Real.exp (-2 * t) * (1 + t + Y t) ^ γ) →
      (∀ t ≥ 0, Y t ≤ A * Real.exp (a * t)) → |z 0| ≤ B →
      ∀ t ≥ 0, Y t ≤ A' * (1 + t) ^ 2 := by
  let b : ℝ := γ * a - 2
  let W : ℝ := (A + 1 + a⁻¹) ^ γ
  let D : ℝ := Real.exp C
  let K0 : ℝ := D * B + D * C
  let K2 : ℝ := D * C * W
  refine ⟨A + K0 + K2, fun z Y z' hz hY hYnonneg hzineq hYa hz0 t ht => ?_⟩
  have hY0 : Y 0 ≤ A := by simpa using hYa 0 le_rfl
  have hA : 0 ≤ A := (hYnonneg 0 le_rfl).trans hY0
  have hB : 0 ≤ B := (abs_nonneg _).trans hz0
  have hW0 : 0 ≤ W := Real.rpow_nonneg (by positivity) _
  have hD : 0 < D := Real.exp_pos C
  have hK0 : 0 ≤ K0 := by dsimp [K0]; positivity
  have hK2 : 0 ≤ K2 := by dsimp [K2]; positivity
  have hzbound : ∀ s ≥ 0, z s ≤ K0 + K2 * s := by
    intro s hs
    have h := z_le_of_Y_growth z Y z' C γ a A B hC hγ ha hz hYnonneg hzineq hYa hz0 s hs
    have hJ : (∫ u in 0..s, Real.exp (b * u)) ≤ s := by
      calc
        (∫ u in 0..s, Real.exp (b * u)) ≤ ∫ _u in 0..s, (1 : ℝ) := by
          apply intervalIntegral.integral_mono_on hs
          · exact Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 s
          · exact Continuous.intervalIntegrable (μ := volume) continuous_const 0 s
          · intro u hu
            apply Real.exp_le_one_iff.2
            exact mul_nonpos_of_nonpos_of_nonneg hb hu.1
        _ = s := by simp
    calc
      z s ≤ D * B + D * C * (1 + W * ∫ u in 0..s, Real.exp (b * u)) := h
      _ ≤ D * B + D * C * (1 + W * s) := by
        nlinarith [mul_le_mul_of_nonneg_left hJ hK2]
      _ = K0 + K2 * s := by dsimp [K0, K2]; ring
  have hzcont : Continuous z := continuous_iff_continuousAt.2 fun t => (hz t).continuousAt
  have hYint : (∫ s in 0..t, (z s - 3)) = Y t - Y 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hY s)
      (Continuous.intervalIntegrable (μ := volume) (hzcont.sub continuous_const) 0 t)
  have hint : (∫ s in 0..t, (z s - 3)) ≤ K0 * t + K2 * (t ^ 2 / 2) := by
    calc
      (∫ s in 0..t, (z s - 3)) ≤ ∫ s in 0..t, (K0 + K2 * s) := by
        apply intervalIntegral.integral_mono_on ht
        · exact Continuous.intervalIntegrable (μ := volume) (hzcont.sub continuous_const) 0 t
        · exact Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 t
        · intro s hs
          linarith [hzbound s hs.1]
      _ = K0 * t + K2 * (t ^ 2 / 2) := by
        rw [intervalIntegral.integral_add
          (Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 t)
          (Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 t),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
          integral_id]
        simp only [smul_eq_mul, sub_zero]
        ring
  have hsq1 : 1 ≤ (1 + t) ^ 2 := by nlinarith [sq_nonneg t]
  have htsq : t ≤ (1 + t) ^ 2 := by nlinarith [sq_nonneg t]
  have ht2sq : t ^ 2 / 2 ≤ (1 + t) ^ 2 := by nlinarith [sq_nonneg t]
  have hAsq : A ≤ A * (1 + t) ^ 2 := by nlinarith
  have h0 := mul_le_mul_of_nonneg_left htsq hK0
  have h2 := mul_le_mul_of_nonneg_left ht2sq hK2
  calc
    Y t = Y 0 + ∫ s in 0..t, (z s - 3) := by linarith
    _ ≤ A + (K0 * t + K2 * (t ^ 2 / 2)) := add_le_add hY0 hint
    _ ≤ A * (1 + t) ^ 2 + (K0 * (1 + t) ^ 2 + K2 * (1 + t) ^ 2) := by linarith
    _ = (A + K0 + K2) * (1 + t) ^ 2 := by ring

/-- **Iterated growth.** While the exponents of the recursion stay positive, `Y` has
exponential growth with the current exponent and a constant fixed before the functions. -/
private lemma iterated_Y_growth_uniform (C γ A B : ℝ) (hC : 0 ≤ C) (hγ : 0 ≤ γ) :
    ∀ k : ℕ, (∀ j < k + 1, 0 < bootstrapExponent γ j) →
      ∃ A' : ℝ, ∀ z Y z' : ℝ → ℝ, (∀ t, HasDerivAt z (z' t) t) →
        (∀ t, HasDerivAt Y (z t - 3) t) → (∀ t ≥ 0, 0 ≤ Y t) →
        (∀ t ≥ 0, z' t ≤ C * Real.exp (-t) * z t + C * Real.exp (-t) +
          C * Real.exp (-2 * t) * (1 + t + Y t) ^ γ) →
        (∀ t ≥ 0, Y t ≤ A * Real.exp (2 * t)) → |z 0| ≤ B →
        ∀ t ≥ 0, Y t ≤ A' * Real.exp (bootstrapExponent γ k * t) := by
  intro k
  induction k with
  | zero =>
      intro _
      exact ⟨A, fun z Y z' _ _ _ _ hY2 _ => hY2⟩
  | succ k ih =>
      intro hpos
      obtain ⟨Ak, hYk⟩ := ih fun j hj => hpos j (by omega)
      have ha : 0 < bootstrapExponent γ k := hpos k (by omega)
      have hb : 0 < γ * bootstrapExponent γ k - 2 := hpos (k + 1) (by omega)
      obtain ⟨A', hA'⟩ :=
        Y_growth_step_uniform C γ (bootstrapExponent γ k) Ak B hC hγ ha hb
      exact ⟨A', fun z Y z' hz hY hYnonneg hzineq hY2 hz0 =>
        hA' z Y z' hz hY hYnonneg hzineq (hYk z Y z' hz hY hYnonneg hzineq hY2 hz0) hz0⟩

/-- **Bounded frequency from quadratic growth.** The bound `Z` depends on `C`, `γ`, `A`, `B`
only. -/
private lemma z_bounded_uniform (C γ A B : ℝ) (hC : 0 ≤ C) (hγ : 0 < γ) (hγ2 : γ < 2) :
    ∃ Z : ℝ, ∀ z Y z' : ℝ → ℝ, (∀ t, HasDerivAt z (z' t) t) → (∀ t ≥ 0, 0 ≤ Y t) →
      (∀ t ≥ 0, z' t ≤ C * Real.exp (-t) * z t + C * Real.exp (-t) +
        C * Real.exp (-2 * t) * (1 + t + Y t) ^ γ) →
      (∀ t ≥ 0, Y t ≤ A * (1 + t) ^ 2) → |z 0| ≤ B → ∀ t ≥ 0, z t ≤ Z := by
  let δ : ℝ := (2 - γ) / 4
  let d : ℝ := 2 * δ
  let W0 : ℝ := (1 + A) * (1 + δ⁻¹) ^ 2
  let W : ℝ := W0 ^ γ
  let b : ℝ := γ * d
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hd : d = (2 - γ) / 2 := by dsimp [d, δ]; ring
  have hb2neg : b - 2 < 0 := by
    dsimp [b]
    rw [hd]
    nlinarith [sq_nonneg (γ - 1)]
  refine ⟨Real.exp C * B + Real.exp C * C * (1 + W * (-1 / (b - 2))),
    fun z Y z' hz hYnonneg hzineq hYa hz0 t ht => ?_⟩
  have hA : 0 ≤ A := by simpa using (hYnonneg 0 le_rfl).trans (hYa 0 le_rfl)
  have hW0 : 0 ≤ W0 := by dsimp [W0]; positivity
  have hW : 0 ≤ W := Real.rpow_nonneg hW0 _
  have hlinear : ∀ t ≥ 0, 1 + t ≤ (1 + δ⁻¹) * Real.exp (δ * t) := by
    intro t ht
    have hExp1 : 1 ≤ Real.exp (δ * t) := Real.one_le_exp_iff.2 (mul_nonneg hδ.le ht)
    have htExp : t ≤ δ⁻¹ * Real.exp (δ * t) := by
      have h := Real.add_one_le_exp (δ * t)
      have hdt : δ * t ≤ Real.exp (δ * t) := by linarith
      calc
        t = δ⁻¹ * (δ * t) := by field_simp
        _ ≤ δ⁻¹ * Real.exp (δ * t) := mul_le_mul_of_nonneg_left hdt (inv_nonneg.2 hδ.le)
    calc
      1 + t ≤ Real.exp (δ * t) + δ⁻¹ * Real.exp (δ * t) := by linarith
      _ = (1 + δ⁻¹) * Real.exp (δ * t) := by ring
  have hsq : ∀ t ≥ 0, (1 + t) ^ 2 ≤ (1 + δ⁻¹) ^ 2 * Real.exp (d * t) := by
    intro t ht
    calc
      (1 + t) ^ 2 ≤ ((1 + δ⁻¹) * Real.exp (δ * t)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (hlinear t ht) 2
      _ = (1 + δ⁻¹) ^ 2 * (Real.exp (δ * t) * Real.exp (δ * t)) := by ring
      _ = (1 + δ⁻¹) ^ 2 * Real.exp (d * t) := by
        rw [← Real.exp_add]
        congr 2
        dsimp [d]
        ring
  have hYW : ∀ t ≥ 0, (1 + t + Y t) ^ γ ≤ W * Real.exp (b * t) := by
    intro t ht
    have htsq : 1 + t ≤ (1 + t) ^ 2 := by nlinarith [sq_nonneg t]
    have hbase : 0 ≤ 1 + t + Y t :=
      add_nonneg (add_nonneg zero_le_one ht) (hYnonneg t ht)
    have hYW0 : 1 + t + Y t ≤ W0 * Real.exp (d * t) := by
      calc
        1 + t + Y t ≤ (1 + t) ^ 2 + A * (1 + t) ^ 2 := by gcongr; exact hYa t ht
        _ = (1 + A) * (1 + t) ^ 2 := by ring
        _ ≤ (1 + A) * ((1 + δ⁻¹) ^ 2 * Real.exp (d * t)) := by
          gcongr
          exact hsq t ht
        _ = W0 * Real.exp (d * t) := by dsimp [W0]; ring
    calc
      (1 + t + Y t) ^ γ ≤ (W0 * Real.exp (d * t)) ^ γ :=
        Real.rpow_le_rpow hbase hYW0 hγ.le
      _ = W0 ^ γ * (Real.exp (d * t)) ^ γ := Real.mul_rpow hW0 (Real.exp_pos _).le
      _ = W * Real.exp (b * t) := by
        dsimp [W, b]
        rw [← Real.exp_mul]
        congr 2
        ring
  have h := z_le_integral_of_rpow_bound z Y z' C γ W b hC hW hz hzineq hYW t ht
  have hJ : (∫ s in 0..t, Real.exp ((b - 2) * s)) ≤ -1 / (b - 2) := by
    rw [integral_exp_mul_real (b - 2) t hb2neg.ne]
    calc
      (Real.exp ((b - 2) * t) - 1) / (b - 2) =
          (1 - Real.exp ((b - 2) * t)) / (-(b - 2)) := by
        rw [← neg_sub (Real.exp ((b - 2) * t)) 1, neg_div_neg_eq]
      _ ≤ 1 / (-(b - 2)) := by
        apply div_le_div_of_nonneg_right _ (neg_pos.2 hb2neg).le
        linarith [Real.exp_pos ((b - 2) * t)]
      _ = -1 / (b - 2) := by
        rw [div_neg, neg_div]
  exact h.trans (by gcongr)

/-- **Uniform frequency bootstrap.** The bound `Z` is fixed before
the functions: it depends only on the constants `C`, `γ`, `A` of the differential inequality
and of the initial growth bound, and on the bound `B` for `|z 0|`. No sign condition on `A` or
`B` is assumed; the hypotheses at `t = 0` give `0 ≤ Y 0 ≤ A` and `0 ≤ |z 0| ≤ B`. -/
theorem frequency_bootstrap_uniform :
    ∀ C γ A B : ℝ, 0 ≤ C → 0 < γ → γ < 2 → ∃ Z : ℝ, ∀ z Y z' : ℝ → ℝ,
      (∀ t, HasDerivAt z (z' t) t) → (∀ t, HasDerivAt Y (z t - 3) t) → (∀ t ≥ 0, 0 ≤ Y t) →
      (∀ t ≥ 0, z' t ≤ C * Real.exp (-t) * z t + C * Real.exp (-t) +
        C * Real.exp (-2 * t) * (1 + t + Y t) ^ γ) →
      (∀ t ≥ 0, Y t ≤ A * Real.exp (2 * t)) → |z 0| ≤ B → ∀ t ≥ 0, z t ≤ Z := by
  intro C γ A B hC hγ hγ2
  classical
  obtain ⟨n, hn⟩ := exists_bootstrapExponent_nonpos γ hγ hγ2
  let N := Nat.find (p := fun m => bootstrapExponent γ m ≤ 0) ⟨n, hn⟩
  have hN : bootstrapExponent γ N ≤ 0 :=
    Nat.find_spec (p := fun m => bootstrapExponent γ m ≤ 0) ⟨n, hn⟩
  have hN0 : N ≠ 0 := by
    intro hN0
    have hN' : bootstrapExponent γ 0 ≤ 0 := by simpa [hN0] using hN
    exact absurd hN' (not_le.2 (zero_lt_two' ℝ))
  have hposN : ∀ j < N, 0 < bootstrapExponent γ j := by
    intro j hj
    exact lt_of_not_ge (Nat.find_min (p := fun m => bootstrapExponent γ m ≤ 0) ⟨n, hn⟩ hj)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hN0
  rw [hk] at hN hposN
  obtain ⟨Ak, hYk⟩ := iterated_Y_growth_uniform C γ A B hC hγ.le k hposN
  have ha : 0 < bootstrapExponent γ k := hposN k (by omega)
  have hb : γ * bootstrapExponent γ k - 2 ≤ 0 := hN
  obtain ⟨A', hYpoly⟩ := Y_quadratic_uniform C γ (bootstrapExponent γ k) Ak B hC hγ.le ha hb
  obtain ⟨Z, hZ⟩ := z_bounded_uniform C γ A' B hC hγ hγ2
  exact ⟨Z, fun z Y z' hz hY hYnonneg hzineq hY2 hz0 =>
    hZ z Y z' hz hYnonneg hzineq
      (hYpoly z Y z' hz hY hYnonneg hzineq (hYk z Y z' hz hY hYnonneg hzineq hY2 hz0) hz0) hz0⟩

/-- Sanity check: the uniform bound with `B = |z 0|` bounds a single triple `(z, Y, z')`. -/
example (z Y z' : ℝ → ℝ) (C γ A : ℝ) (hC : 0 ≤ C) (hγ : 0 < γ) (hγ2 : γ < 2)
    (hz : ∀ t, HasDerivAt z (z' t) t)
    (hY : ∀ t, HasDerivAt Y (z t - 3) t)
    (hYnonneg : ∀ t ≥ 0, 0 ≤ Y t)
    (hzineq : ∀ t ≥ 0, z' t ≤ C * Real.exp (-t) * z t + C * Real.exp (-t) +
      C * Real.exp (-2 * t) * (1 + t + Y t) ^ γ)
    (hY2 : ∀ t ≥ 0, Y t ≤ A * Real.exp (2 * t)) :
    ∃ Z, ∀ t ≥ 0, z t ≤ Z := by
  obtain ⟨Z, hZ⟩ := frequency_bootstrap_uniform C γ A |z 0| hC hγ hγ2
  exact ⟨Z, hZ z Y z' hz hY hYnonneg hzineq hY2 le_rfl⟩

end ThermalCrystals.Ground
