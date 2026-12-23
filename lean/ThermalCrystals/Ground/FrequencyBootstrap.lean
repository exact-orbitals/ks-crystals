module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A differential inequality for the frequency

Let `Y ≥ 0` and `z` be functions of `t ≥ 0` with `Y' = z - 3` and `z' ≤ C e^{-t} z + C e^{-t} + C
e^{-2t} (1 + t + Y)^γ`, where `γ < 2`. The integrating factor `exp (C e^{-t})`, which is bounded
above and below, removes the linear term. A bound `Y ≤ A e^{a t}` then improves to the exponent `γ
a - 2`, and after finitely many steps the exponent is not positive.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace ThermalCrystals.Ground

lemma integral_exp_mul_real (a t : ℝ) (ha : a ≠ 0) :
    ∫ s in 0..t, Real.exp (a * s) = (Real.exp (a * t) - 1) / a := by
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun y : ℝ => Real.exp (a * y) / a) (Real.exp (a * x)) x := by
    intro x _
    simpa [ha] using ((hasDerivAt_id x).const_mul a).exp.div_const a
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 t)]
  simp only [mul_zero, Real.exp_zero]
  field_simp

lemma le_integral_of_rpow_bound
    (z Y z' : ℝ → ℝ) (C γ B b : ℝ) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hz : ∀ t, HasDerivAt z (z' t) t)
    (hzineq : ∀ t ≥ 0, z' t ≤ C * Real.exp (-t) * z t + C * Real.exp (-t) +
      C * Real.exp (-2 * t) * (1 + t + Y t) ^ γ)
    (hW : ∀ t ≥ 0, (1 + t + Y t) ^ γ ≤ B * Real.exp (b * t)) :
    ∀ t ≥ 0, z t ≤ Real.exp C * |z 0| + Real.exp C * C *
      (1 + B * ∫ s in 0..t, Real.exp ((b - 2) * s)) := by
  let D : ℝ := Real.exp C
  let w : ℝ → ℝ := fun t => Real.exp (C * Real.exp (-t)) * z t
  let f : ℝ → ℝ := fun t => D * C *
    (Real.exp (-t) + B * Real.exp ((b - 2) * t))
  have hD : 0 ≤ D := (Real.exp_pos C).le
  have hfcont : Continuous f := by fun_prop
  have hw (x : ℝ) : HasDerivAt w
      (Real.exp (C * Real.exp (-x)) * (z' x - C * Real.exp (-x) * z x)) x := by
    have he : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_id x).neg.exp
    convert he.const_mul C |>.exp.mul (hz x) using 1; ring
  have hwbound (x : ℝ) (hx : 0 ≤ x) :
      Real.exp (C * Real.exp (-x)) * (z' x - C * Real.exp (-x) * z x) ≤ f x := by
    have hexp : Real.exp (C * Real.exp (-x)) ≤ D := by
      apply Real.exp_le_exp.2
      exact mul_le_of_le_one_right hC (Real.exp_le_one_iff.2 (neg_nonpos.2 hx))
    have hforcing : Real.exp (-2 * x) * (1 + x + Y x) ^ γ ≤
        B * Real.exp ((b - 2) * x) := by
      calc
        Real.exp (-2 * x) * (1 + x + Y x) ^ γ ≤
            Real.exp (-2 * x) * (B * Real.exp (b * x)) :=
          mul_le_mul_of_nonneg_left (hW x hx) (Real.exp_pos _).le
        _ = B * (Real.exp (-2 * x) * Real.exp (b * x)) := by ring
        _ = B * Real.exp ((b - 2) * x) := by
          rw [← Real.exp_add]
          congr 2
          ring
    calc
      Real.exp (C * Real.exp (-x)) * (z' x - C * Real.exp (-x) * z x) ≤
          Real.exp (C * Real.exp (-x)) *
            (C * Real.exp (-x) + C * (B * Real.exp ((b - 2) * x))) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        linarith [hzineq x hx, mul_le_mul_of_nonneg_left hforcing hC]
      _ ≤ D * (C * Real.exp (-x) + C * (B * Real.exp ((b - 2) * x))) := by
        apply mul_le_mul_of_nonneg_right hexp
        positivity
      _ = f x := by ring
  let F : ℝ → ℝ := fun t => w t - ∫ s in 0..t, f s
  have hF (x : ℝ) : HasDerivAt F
      (Real.exp (C * Real.exp (-x)) * (z' x - C * Real.exp (-x) * z x) - f x) x :=
    (hw x).sub (intervalIntegral.integral_hasDerivAt_right
      (hfcont.intervalIntegrable _ _) hfcont.aestronglyMeasurable.stronglyMeasurableAtFilter
      hfcont.continuousAt)
  have hFanti : AntitoneOn F (Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    · exact fun x _ => (hF x).continuousAt.continuousWithinAt
    · exact fun x _ => (hF x).hasDerivWithinAt
    · intro x hx
      have hx0 : 0 < x := by simpa using hx
      exact sub_nonpos.2 (hwbound x hx0.le)
  intro t ht
  have htF : F t ≤ F 0 := hFanti (by simp) ht ht
  have hwint : w t ≤ w 0 + ∫ s in 0..t, f s := by
    dsimp [F] at htF
    simpa using sub_le_iff_le_add.1 htF
  have hJ0 : 0 ≤ ∫ s in 0..t, Real.exp ((b - 2) * s) :=
    intervalIntegral.integral_nonneg ht fun _ _ => (Real.exp_pos _).le
  have hfint : (∫ s in 0..t, f s) = D * C *
      ((1 - Real.exp (-t)) + B * ∫ s in 0..t, Real.exp ((b - 2) * s)) := by
    dsimp [f]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 t)
      (Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 t),
      intervalIntegral.integral_const_mul]
    congr 3
    calc
      (∫ x in 0..t, Real.exp (-x)) = (Real.exp (-t) - 1) / -1 := by
        simpa only [neg_one_mul] using integral_exp_mul_real (-1) t (by norm_num)
      _ = 1 - Real.exp (-t) := by ring
  have hfint_le : (∫ s in 0..t, f s) ≤ D * C *
      (1 + B * ∫ s in 0..t, Real.exp ((b - 2) * s)) := by
    rw [hfint]
    gcongr
    linarith [Real.exp_pos (-t)]
  have hwle : w t ≤ D * |z 0| + D * C *
      (1 + B * ∫ s in 0..t, Real.exp ((b - 2) * s)) := by
    calc
      w t ≤ w 0 + ∫ s in 0..t, f s := hwint
      _ ≤ D * |z 0| + D * C *
          (1 + B * ∫ s in 0..t, Real.exp ((b - 2) * s)) := by
        have hw0 : w 0 ≤ D * |z 0| := by
          dsimp [w, D]
          simpa using mul_le_mul_of_nonneg_left (le_abs_self (z 0)) (Real.exp_pos C).le
        linarith
  have hR : 0 ≤ D * |z 0| + D * C *
      (1 + B * ∫ s in 0..t, Real.exp ((b - 2) * s)) := by positivity
  calc
    z t = Real.exp (-(C * Real.exp (-t))) * w t := by
      dsimp [w]
      rw [← mul_assoc, ← Real.exp_add]
      simp
    _ ≤ Real.exp (-(C * Real.exp (-t))) * (D * |z 0| + D * C *
        (1 + B * ∫ s in 0..t, Real.exp ((b - 2) * s))) :=
      mul_le_mul_of_nonneg_left hwle (Real.exp_pos _).le
    _ ≤ D * |z 0| + D * C *
        (1 + B * ∫ s in 0..t, Real.exp ((b - 2) * s)) := by
      apply mul_le_of_le_one_left hR
      apply Real.exp_le_one_iff.2
      exact neg_nonpos.2 (mul_nonneg hC (Real.exp_pos _).le)

lemma rpow_bound_of_integral_growth
    (Y : ℝ → ℝ) (a A γ : ℝ) (ha : 0 < a) (hA : 0 ≤ A) (hγ : 0 ≤ γ)
    (hYnonneg : ∀ t ≥ 0, 0 ≤ Y t)
    (hYa : ∀ t ≥ 0, Y t ≤ A * Real.exp (a * t)) :
    ∀ t ≥ 0, (1 + t + Y t) ^ γ ≤
      (A + 1 + a⁻¹) ^ γ * Real.exp ((γ * a) * t) := by
  intro t ht
  have hExp1 : 1 ≤ Real.exp (a * t) := Real.one_le_exp_iff.2 (mul_nonneg ha.le ht)
  have htExp : t ≤ a⁻¹ * Real.exp (a * t) := by
    have h := Real.add_one_le_exp (a * t)
    have hat : a * t ≤ Real.exp (a * t) := by linarith
    calc
      t = a⁻¹ * (a * t) := by field_simp
      _ ≤ a⁻¹ * Real.exp (a * t) := mul_le_mul_of_nonneg_left hat (inv_nonneg.2 ha.le)
  have hW : 1 + t + Y t ≤ (A + 1 + a⁻¹) * Real.exp (a * t) := by
    calc
      1 + t + Y t ≤ 1 + a⁻¹ * Real.exp (a * t) + A * Real.exp (a * t) := by
        gcongr
        exact hYa t ht
      _ ≤ a⁻¹ * Real.exp (a * t) + Real.exp (a * t) + A * Real.exp (a * t) := by
        linarith
      _ = (A + 1 + a⁻¹) * Real.exp (a * t) := by ring
  have hbase : 0 ≤ 1 + t + Y t :=
    add_nonneg (add_nonneg zero_le_one ht) (hYnonneg t ht)
  calc
    (1 + t + Y t) ^ γ ≤ ((A + 1 + a⁻¹) * Real.exp (a * t)) ^ γ :=
      Real.rpow_le_rpow hbase hW hγ
    _ = (A + 1 + a⁻¹) ^ γ * (Real.exp (a * t)) ^ γ :=
      Real.mul_rpow (by positivity) (Real.exp_pos _).le
    _ = (A + 1 + a⁻¹) ^ γ * Real.exp ((γ * a) * t) := by
      rw [← Real.exp_mul]
      congr 2
      ring

def improvedExponent (γ : ℝ) : ℕ → ℝ
  | 0 => 2
  | n + 1 => γ * improvedExponent γ n - 2

lemma exists_improvedExponent_nonpos (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) :
    ∃ n, improvedExponent γ n ≤ 0 := by
  let q : ℝ := γ / 2
  have hq : q < 1 := by dsimp [q]; linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < γ⁻¹ by positivity) hq
  have hbound : ∀ m : ℕ, (∀ k < m, 0 < improvedExponent γ k) →
      improvedExponent γ m ≤ 2 * q ^ m := by
    intro m
    induction m with
    | zero => simp [improvedExponent, q]
    | succ m ih =>
      intro hpos
      have hprev : improvedExponent γ m ≤ 2 * q ^ m :=
        ih fun k hk => hpos k (Nat.lt_trans hk (Nat.lt_succ_self m))
      have ham : 0 < improvedExponent γ m := hpos m (Nat.lt_succ_self m)
      have hqpow : q ^ m ≤ 1 := pow_le_one₀ (by dsimp [q]; positivity) hq.le
      have ham2 : improvedExponent γ m ≤ 2 := hprev.trans (by nlinarith)
      have hga : γ * improvedExponent γ m ≤ 4 := by nlinarith
      calc
        improvedExponent γ (m + 1) = γ * improvedExponent γ m - 2 := rfl
        _ ≤ q * improvedExponent γ m := by dsimp [q]; nlinarith
        _ ≤ q * (2 * q ^ m) := mul_le_mul_of_nonneg_left hprev (by dsimp [q]; positivity)
        _ = 2 * q ^ (m + 1) := by ring
  by_contra! hpos
  have han := hbound n fun k _ => hpos k
  have hsmall : improvedExponent γ n < 2 / γ := by
    calc
      improvedExponent γ n ≤ 2 * q ^ n := han
      _ < 2 * γ⁻¹ := mul_lt_mul_of_pos_left hn (by norm_num)
      _ = 2 / γ := by ring
  have hnext : improvedExponent γ (n + 1) < 0 := by
    change γ * improvedExponent γ n - 2 < 0
    have := (lt_div_iff₀ hγ).1 hsmall
    nlinarith
  exact (not_lt_of_ge (le_of_lt (hpos (n + 1)))) hnext

end ThermalCrystals.Ground
