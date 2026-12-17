import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! # The lower count gate for the upper-transition comparison
The gate and its derivatives have the same exponential factor. This is
what lets the lower derivative cost be paid relative to the accepted mass.
-/

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff

namespace ThermalCrystals

/-- Smooth positive-part approximation, with derivative in the unit interval. -/
def countRamp (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, Real.smoothTransition u

theorem countRamp_hasDerivAt (t : ℝ) :
    HasDerivAt countRamp (Real.smoothTransition t) t :=
  intervalIntegral.integral_hasDerivAt_right (Real.smoothTransition.continuous.intervalIntegrable _ _)
    Real.smoothTransition.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    Real.smoothTransition.continuous.continuousAt

theorem countRamp_smooth : ContDiff ℝ ∞ countRamp := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t => (countRamp_hasDerivAt t).differentiableAt, ?_⟩
  rw [show deriv countRamp = Real.smoothTransition from funext fun t => (countRamp_hasDerivAt t).deriv]
  exact Real.smoothTransition.contDiff

private theorem ramp_zero {t : ℝ} (ht : t ≤ 0) : countRamp t = 0 := by
  have := intervalIntegral.integral_congr (μ := volume) (f := Real.smoothTransition) (g := fun _ => (0 : ℝ))
    (a := 0) (b := t) (fun x hx => Real.smoothTransition.zero_of_nonpos
      ((uIcc_of_ge ht ▸ hx : x ∈ Icc t 0).2))
  simpa [countRamp] using this

private theorem ramp_nonneg (t : ℝ) : 0 ≤ countRamp t := by
  rcases le_total t 0 with h | h
  · simp [ramp_zero h]
  exact intervalIntegral.integral_nonneg_of_forall h Real.smoothTransition.nonneg

private theorem ramp_lower (t : ℝ) : t - 1 ≤ countRamp t := by
  rcases le_total t 1 with h | h
  · linarith [ramp_nonneg t]
  have hstep := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (Real.smoothTransition.continuous.intervalIntegrable (0 : ℝ) 1)
    (Real.smoothTransition.continuous.intervalIntegrable 1 t)
  have flat := intervalIntegral.integral_congr (μ := volume) (f := Real.smoothTransition) (g := fun _ => (1 : ℝ))
    (a := 1) (b := t) (fun x hx => Real.smoothTransition.one_of_one_le
      ((uIcc_of_le h ▸ hx : x ∈ Icc 1 t).1))
  change _ ≤ ∫ u in (0 : ℝ)..t, Real.smoothTransition u
  rw [← hstep, flat, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  linarith only [show 0 ≤ ∫ u in (0 : ℝ)..1, Real.smoothTransition u from ramp_nonneg 1]

/-- The smooth count gate is one above the threshold. Its small positive
value below threshold permits the logarithmic derivative bound at every count. -/
def lowerCountGate (K α n : ℝ) : ℝ := Real.exp (-(K ^ α) * countRamp (K - n))

theorem lowerCountGate_at_threshold {K α n : ℝ} (h : K ≤ n) : lowerCountGate K α n = 1 := by
  simp [lowerCountGate, ramp_zero (sub_nonpos.mpr h)]

theorem lowerCountGate_bounds {K α : ℝ} (hK : 0 ≤ K) (n : ℝ) : lowerCountGate K α n ∈ Ioc 0 1 :=
  ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (Real.rpow_nonneg hK _)) (ramp_nonneg _))⟩

theorem lowerCountGate_smooth (K α : ℝ) : ContDiff ℝ ∞ (lowerCountGate K α) :=
  ((contDiff_const.mul (countRamp_smooth.comp (contDiff_const.sub contDiff_id)))).exp

theorem lowerCountGate_deriv (K α n : ℝ) : deriv (lowerCountGate K α) n =
    K ^ α * Real.smoothTransition (K - n) * lowerCountGate K α n := by
  have arg : HasDerivAt (fun x : ℝ => K - x) (-1) n := by simpa using (hasDerivAt_id n).const_sub K
  have h := ((((countRamp_hasDerivAt (K - n)).comp n arg).const_mul (-(K ^ α))).exp).deriv
  change deriv (fun x => Real.exp (-(K ^ α) * countRamp (K - x))) n = _
  rw [show deriv (fun x => Real.exp (-(K ^ α) * countRamp (K - x))) n = _ from h]
  dsimp [lowerCountGate]
  ring

/-- The total weighted derivative cost in the configuration coordinates has
no factor depending on the number of tags. The input array is the Cartesian
gradient of the smooth count used at this configuration. -/
theorem lowerCountGate_gradient_cost {ι : Type*} [Fintype ι] {K α n : ℝ}
    (dn : ι → ℝ) :
    (∑ i, (deriv (lowerCountGate K α) n * dn i)^2) ≤
      (K ^ α)^2 * (lowerCountGate K α n)^2 * ∑ i, (dn i)^2 := by
  simp only [mul_pow, ← Finset.mul_sum]
  rw [lowerCountGate_deriv]
  have ht := Real.smoothTransition.le_one (K - n)
  have hn := Real.smoothTransition.nonneg (K - n)
  have hs : Real.smoothTransition (K-n) ^ 2 ≤ 1 := (sq_le_one_iff₀ hn).mpr ht
  have factor := mul_le_mul_of_nonneg_right hs
    (show 0 ≤ (K ^ α)^2 * (lowerCountGate K α n)^2 from by positivity)
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  nlinarith only [factor]

/-- On the unwanted part of the trial, even the mass before multiplication
by the two remaining contractions is exponentially small. -/
theorem lowerCountGate_low_mass {K α n : ℝ} (hK : 4 ≤ K) (hn : n ≤ K / 2) :
    lowerCountGate K α n ^ 2 ≤ Real.exp (-(1/2 : ℝ) * K ^ (1 + α)) := by
  have hK' : 0 < K := by linarith
  have h := ramp_lower (K - n)
  have lower : K / 4 ≤ countRamp (K - n) := by linarith
  rw [lowerCountGate, sq, ← Real.exp_add, Real.rpow_add hK', Real.rpow_one]
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_left lower (Real.rpow_nonneg hK'.le α)]

/-- A cap at the outer count scale `b = AK`. Its derivative vanishes below
`b` and above `2b`. -/
def upperCountGate (b n : ℝ) : ℝ := Real.smoothTransition (2 - n / b)

theorem upperCountGate_one {b n : ℝ} (hb : 0 < b) (hn : n ≤ b) :
    upperCountGate b n = 1 := Real.smoothTransition.one_of_one_le
  (by have := (div_le_one hb).mpr hn; linarith)

theorem upperCountGate_zero {b n : ℝ} (hb : 0 < b) (hn : 2*b ≤ n) :
    upperCountGate b n = 0 := Real.smoothTransition.zero_of_nonpos
  (by have := (le_div_iff₀ hb).mpr hn; linarith)

private theorem upperCountGate_off {b n : ℝ} (hb : 0 < b) (hn : n ∉ Icc b (2*b)) :
    deriv (upperCountGate b) n = 0 := by
  by_cases low : n < b
  · have eqn : upperCountGate b =ᶠ[𝓝 n] (fun _ => (1 : ℝ)) :=
      (gt_mem_nhds low).mono fun _ h => upperCountGate_one hb h.le
    rw [eqn.deriv_eq, deriv_const]
  · have high : 2*b < n := lt_of_not_ge (fun h => hn ⟨le_of_not_gt low, h⟩)
    have eqn : upperCountGate b =ᶠ[𝓝 n] (fun _ => (0 : ℝ)) :=
      (lt_mem_nhds high).mono fun _ h => upperCountGate_zero hb h.le
    rw [eqn.deriv_eq, deriv_const]

/-- If a smooth count has configuration-gradient square at most `L*n`, the
cap derivative costs at most `C*L/b` *on the upper transition alone*.
The same `C` works for every number of spatial coordinates. -/
theorem upperCountGate_gradient_cost :
    ∃ C ≥ (0 : ℝ), ∀ {ι : Type*} [Fintype ι] {b n L : ℝ} (dn : ι → ℝ),
      0 < b → 0 ≤ L → (∑ i, dn i ^ 2) ≤ L*n →
      (∑ i, (deriv (upperCountGate b) n * dn i)^2) ≤
        (Icc b (2*b)).indicator (fun _ => C*L/b) n := by
  obtain ⟨B, bound⟩ := (isCompact_Icc (α := ℝ) (a := 0) (b := 1)).exists_bound_of_continuousOn
    (f := deriv Real.smoothTransition) ((Real.smoothTransition.contDiff (n := 2)).continuous_deriv
      (by norm_num)).continuousOn
  refine ⟨2*B^2, by positivity, ?_⟩
  intro ι _ b n L dn hb hL grad
  by_cases active : n ∈ Icc b (2*b)
  · rw [indicator_of_mem active]
    have arg : 2 - n / b ∈ Icc (0 : ℝ) 1 := by
      have h1 := (div_le_iff₀ hb).mpr active.2
      have h2 := (one_le_div hb).mpr active.1
      constructor <;> linarith
    have derivative := (((Real.smoothTransition.contDiff (n := 1)).differentiable
      (by simp) (2 - n / b)).hasDerivAt.comp n (((hasDerivAt_id n).div_const b).const_sub 2)).deriv
    have d : deriv (upperCountGate b) n = -(deriv Real.smoothTransition (2 - n/b))/b := by
      change deriv (fun x => Real.smoothTransition (2 - x/b)) n = _
      simpa only [Function.comp_def, mul_neg, mul_one_div, id_eq, neg_div] using derivative
    have derBound := bound (2 - n / b) arg
    rw [Real.norm_eq_abs] at derBound
    have sqBound := mul_self_le_mul_self (abs_nonneg _) derBound
    rw [← sq, sq_abs, ← sq] at sqBound
    simp only [mul_pow, ← Finset.mul_sum, d, div_pow, neg_sq]
    calc
      _ ≤ (B^2 / b^2) * (L * (2*b)) :=
        mul_le_mul (div_le_div_of_nonneg_right sqBound (sq_nonneg _))
          (grad.trans (mul_le_mul_of_nonneg_left active.2 hL))
          (Finset.sum_nonneg fun i _ => sq_nonneg _) (by positivity)
      _ = _ := by field_simp
  · simp [upperCountGate_off hb active, indicator_of_notMem active]

/-- The full squared-gradient cost at one radius. The lower and collar terms
are paid relative to the lower gate times the cap. Only the outer derivative
has an absolute event cost. The index can contain all ordered tags and axes. -/
theorem radialCountGate_gradient_cost :
    ∃ C ≥ (0 : ℝ), ∀ {ι : Type*} [Fintype ι] {K α b n u v L J : ℝ}
      (dn du dv : ι → ℝ), 0 ≤ K → 0 < b → 0 ≤ L → 0 ≤ J → n ≤ u →
      (∑ i, dn i^2) ≤ L*n → (∑ i, du i^2) ≤ L*u → (∑ i, dv i^2) ≤ J*v →
      let l := lowerCountGate K α n
      let a := upperCountGate b u
      let h := upperCountGate (1/4) v
      let df i := (deriv (lowerCountGate K α) n * dn i * a +
        l * (deriv (upperCountGate b) u * du i)) * h +
        (l*a) * (deriv (upperCountGate (1/4)) v * dv i)
      (∑ i, (df i)^2) ≤ 3 * (((K^α)^2 * L*(2*b) + 4*C*J)*(l*a)^2 +
        (Icc b (2*b)).indicator (fun _ => C*L/b) u) := by
  obtain ⟨C, hC, cost⟩ := upperCountGate_gradient_cost
  refine ⟨C, hC, ?_⟩
  intro ι _ K α b n u v L J dn du dv hK hb hL hJ order gn gu gv l a h df
  have unit (d t : ℝ) : upperCountGate d t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hl := lowerCountGate_bounds (α := α) hK n
  have ha := unit b u
  have hh := unit (1/4) v
  have mon {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : x^2 ≤ 1 := (sq_le_one_iff₀ hx.1).mpr hx.2
  have lower : (∑ i, (deriv (lowerCountGate K α) n * dn i * (a*h))^2) ≤
      (K ^ α)^2 * L*(2*b)*(l*a)^2 := by
    by_cases bad : 2*b ≤ u
    · have eq : a = 0 := upperCountGate_zero hb bad
      simp [eq]
    have small := order.trans (le_of_not_ge bad)
    have cmp := (lowerCountGate_gradient_cost (K := K) (α := α) (n := n) dn).trans
      (mul_le_mul_of_nonneg_left (gn.trans (mul_le_mul_of_nonneg_left small hL)) (by positivity))
    simp only [mul_pow _ (a*h), ← Finset.sum_mul]
    have ha' : (a*h)^2 ≤ a^2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (mon hh)
    calc
      _ ≤ ((K ^ α)^2 * l^2 * (L * (2*b))) * a^2 :=
        mul_le_mul cmp ha' (sq_nonneg _) (by positivity)
      _ = _ := by ring
  have outer : (∑ i, ((l*h) * (deriv (upperCountGate b) u * du i))^2) ≤
      (Icc b (2*b)).indicator (fun _ => C*L/b) u := by
    simp only [mul_pow (l*h), ← Finset.mul_sum]
    exact (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (mon ⟨mul_nonneg hl.1.le hh.1, (mul_le_of_le_one_right hl.1.le hh.2).trans hl.2⟩)).trans (cost du hb hL gu)
  have collar : (∑ i, ((l*a) * (deriv (upperCountGate (1/4)) v * dv i))^2) ≤
      4*C*J*(l*a)^2 := by
    have hv := cost dv (show 0 < (1/4 : ℝ) by norm_num) hJ gv
    have bound : (∑ i, (deriv (upperCountGate (1/4)) v * dv i)^2) ≤ 4*C*J := by
      by_cases inside : v ∈ Icc (1/4 : ℝ) (2*(1/4))
      · rw [indicator_of_mem inside] at hv
        linarith
      · rw [indicator_of_notMem inside] at hv
        linarith [mul_nonneg hC hJ]
    simp only [mul_pow (l*a), ← Finset.mul_sum]
    linarith only [mul_le_mul_of_nonneg_left bound (sq_nonneg (l*a))]
  let x i := deriv (lowerCountGate K α) n * dn i * (a*h)
  let y i := (l*h) * (deriv (upperCountGate b) u * du i)
  let z i := (l*a) * (deriv (upperCountGate (1/4)) v * dv i)
  have point i : (df i)^2 ≤ 3 * (x i ^ 2 + y i ^ 2 + z i ^ 2) := by
    have eq : df i = x i + y i + z i := by dsimp [df, x, y, z]; ring
    rw [eq]
    nlinarith only [sq_nonneg (x i-y i), sq_nonneg (y i-z i), sq_nonneg (x i-z i)]
  have sum := Finset.sum_le_sum (s := Finset.univ) fun i _ => point i
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at sum
  dsimp only [x, y, z] at sum
  linarith only [sum, lower, outer, collar]

end ThermalCrystals
