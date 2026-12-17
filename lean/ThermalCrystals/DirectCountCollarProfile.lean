import ThermalCrystals.GibbsRadialBoundaryTrial
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-! # A single smooth profile for the direct count collar -/
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace ThermalCrystals.PhysicalBoundary

/-- The radial argument is the signed distance from the boundary divided by
the strip half-width. At the edge of the forbidden strip the weight exceeds
one half, so the same statistic enforces a gap and bounds the inverse widths. -/
def collarProfile (t : ℝ) : ℝ := (1+t^2)^(-(3/5):ℝ)

theorem collarProfile_smooth : ContDiff ℝ ∞ collarProfile :=
  (show ContDiff ℝ ∞ (fun t : ℝ => 1+t^2) by fun_prop).rpow_const_of_ne
    (fun t => (show 0 < 1+t^2 by positivity).ne')

theorem collarProfile_integrable : Integrable collarProfile := by
  have h := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure ℝ))
    (r:=6/5) (by norm_num : (Module.finrank ℝ ℝ:ℝ) < 6/5)
  unfold collarProfile
  simpa only [Real.norm_eq_abs, sq_abs, show -(6/5:ℝ)/2=-(3/5) by norm_num] using h

theorem collarProfile_range (t : ℝ) : 0 < collarProfile t ∧ collarProfile t ≤ 1 :=
  ⟨Real.rpow_pos_of_pos (by positivity) _,Real.rpow_le_one_of_one_le_of_nonpos
    (by linarith [sq_nonneg t]) (by norm_num)⟩

theorem collarProfile_strip {t : ℝ} (ht : |t| ≤ 1) : 1/2 < collarProfile t := by
  have base : 1+t^2 ≤ 2 := by nlinarith [sq_abs t,mul_self_le_mul_self (abs_nonneg t) ht]
  have a := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : 1 < (2:ℝ))
    (by norm_num : (-1:ℝ) < -(3/5))
  have b := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1+t^2) base (by norm_num : -(3/5:ℝ) ≤ 0)
  norm_num at a
  exact a.trans_le b

theorem collarProfile_deriv (t : ℝ) :
    HasDerivAt collarProfile (-(6/5)*t/(1+t^2)*collarProfile t) t := by
  have ht : 0 < 1+t^2 := by positivity
  have h : HasDerivAt (fun s : ℝ => 1+s^2) (2*t) t := by
    convert ((hasDerivAt_id' t).pow 2).const_add (1:ℝ) using 1
    simp
  apply (h.rpow_const (p:=-(3/5)) (Or.inl ht.ne')).congr_deriv
  rw [Real.rpow_sub ht, Real.rpow_one]
  unfold collarProfile
  ring

/-- The derivative cost of the collar is bounded by its value, uniformly on
the line, including where many old tags approach the window boundary. -/
theorem collarProfile_deriv_sq (t : ℝ) : (deriv collarProfile t)^2 ≤ collarProfile t := by
  have h := collarProfile_range t
  have ht : 0 < 1+t^2 := by positivity
  have factor : |-(6/5:ℝ)*t/(1+t^2)| ≤ 1 := by
    rw [abs_div,abs_mul, abs_of_pos ht,div_le_one ht]
    norm_num
    nlinarith [sq_nonneg (|t|-1),sq_abs t,abs_nonneg t]
  rw [(collarProfile_deriv t).deriv, mul_pow]
  have sqf : (-(6/5:ℝ)*t/(1+t^2))^2 ≤ 1 := by
    simpa [← sq, sq_abs] using mul_self_le_mul_self (abs_nonneg _) factor
  nlinarith [mul_le_mul_of_nonneg_right sqf (sq_nonneg (collarProfile t)),
    mul_nonneg h.1.le (sub_nonneg.mpr h.2)]


theorem collarProfile_inverse_width {t : ℝ} (ht : 1 ≤ |t|) :
    |t| ^ (-(6/5):ℝ) ≤ 2*collarProfile t := by
  have one : 1 ≤ t^2 := by nlinarith [mul_self_le_mul_self (by norm_num : 0 ≤ (1:ℝ)) ht,sq_abs t]
  have bound := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1+t^2)
    (by linarith : 1+t^2 ≤ 2*t^2) (by norm_num : -(3/5:ℝ) ≤ 0)
  have hpow : (t^2) ^ (-(3/5):ℝ) = |t| ^ (-(6/5):ℝ) := by
    rw [← sq_abs,← Real.rpow_natCast_mul (abs_nonneg t)]
    norm_num
  rw [Real.mul_rpow (by norm_num) (sq_nonneg t),hpow] at bound
  have lower : 1/2 ≤ (2:ℝ)^(-(3/5):ℝ) := by
    have h := (collarProfile_strip (t:=1) (by norm_num)).le
    norm_num [collarProfile] at h ⊢
    exact h
  have mult := mul_le_mul_of_nonneg_right lower (Real.rpow_nonneg (abs_nonneg t) (-(6/5):ℝ))
  change _ ≤ 2*((1+t^2)^(-(3/5):ℝ))
  linarith

/-- One scalar budget on the near-boundary tags gives a genuine gap and
bounds the sum of inverse widths for every admitted near-boundary tag. -/
theorem collarProfile_gap_and_inverse_sum {ι : Type*} (near : Finset ι) (t : ι → ℝ)
    {D : ℝ} (mass : (∑ i ∈ near, collarProfile (t i)) ≤ D) (active : D ≤ 1/2) :
    (∀ i ∈ near, 1 < |t i|) ∧ (∑ i ∈ near, |t i| ^ (-(6/5):ℝ)) ≤ 2*D := by
  have gap (i) (hi : i ∈ near) : 1 < |t i| := by
    by_contra! small
    have ub := Finset.single_le_sum (f:=fun i => collarProfile (t i))
      (fun j _ => (collarProfile_range (t j)).1.le) hi
    exact (not_lt_of_ge ((ub.trans mass).trans active)) (collarProfile_strip small)
  refine ⟨gap,?_⟩
  calc
    _ ≤ ∑ i ∈ near, 2*collarProfile (t i) :=
      Finset.sum_le_sum fun i hi => collarProfile_inverse_width (gap i hi).le
    _ ≤ 2*D := by rw [← Finset.mul_sum]; linarith


/-- On an actual lifted inside list, the single smooth statistic supplies the
inverse-six-fifths bound for the clipped widths used by the window bank.
Each deep tag costs at most the tail at distance r. -/
theorem collarProfile_clipped_widths {n : ℕ} (z : Phys) (y : Fin n → Phys)
    {R W r ℓ D : ℝ} (hr : 0 < r) (hl : 0 < ℓ) (hW : 1 ≤ W)
    (inside : ∀ i, ‖y i-z‖ ≤ R) :
    let d := fun i => R-‖y i-z‖
    let near := Finset.univ.filter fun i => d i ≤ r
    (∑ i ∈ near, collarProfile (d i/ℓ)) ≤ D → D ≤ 1/2 →
    (∀ i, 0 < BlobBudget.clippedRadius z R W r (y i)) ∧
    (∑ i, (2*BlobBudget.clippedRadius z R W r (y i)/ℓ)^(-(6/5):ℝ)) ≤
      2*D + n*(r/ℓ)^(-(6/5):ℝ) := by
  classical
  intro d near mass active
  have good := collarProfile_gap_and_inverse_sum near (fun i => d i/ℓ) mass active
  have cap : r ≤ W*r := le_mul_of_one_le_left hr.le hW
  let T := (r/ℓ)^(-(6/5):ℝ)
  have tail : 0 ≤ T := Real.rpow_nonneg (div_nonneg hr.le hl.le) _
  have dn i : 0 ≤ d i := sub_nonneg.mpr (inside i)
  have nearEq i (h : d i ≤ r) : BlobBudget.clippedRadius z R W r (y i) = d i/2 :=
    min_eq_left (by change d i/2 ≤ W*r; linarith)
  have far i (h : ¬ d i ≤ r) : r/2 ≤ BlobBudget.clippedRadius z R W r (y i) :=
    le_min (by change r/2 ≤ d i/2; linarith) (by linarith)
  have gap i (h : d i ≤ r) : 1 < d i/ℓ := by
    simpa only [abs_of_nonneg (div_nonneg (dn i) hl.le)] using
      good.1 i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  refine ⟨fun i => ?_,?_⟩
  · by_cases h : d i ≤ r
    · rw [nearEq i h]
      have pos := (lt_div_iff₀ hl).mp (gap i h)
      linarith
    · linarith [far i h]
  · calc
      _ ≤ ∑ i, ((if d i ≤ r then 2*collarProfile (d i/ℓ) else 0)+T) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases h : d i ≤ r
        · rw [if_pos h,nearEq i h,show 2*(d i/2)/ℓ=d i/ℓ by ring]
          have est := collarProfile_inverse_width (t:=d i/ℓ) (by rw [abs_of_nonneg (div_nonneg (dn i) hl.le)]; exact (gap i h).le)
          rw [abs_of_nonneg (div_nonneg (dn i) hl.le)] at est
          linarith
        · rw [if_neg h,zero_add]
          exact Real.rpow_le_rpow_of_nonpos (div_pos hr hl)
            (div_le_div_of_nonneg_right (by linarith [far i h]) hl.le) (by norm_num)
      _ ≤ _ := by
        rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.mul_sum]
        change 2*(∑ i ∈ near, collarProfile (d i/ℓ)) + (∑ _ : Fin n, T) ≤ _
        simpa [T] using add_le_add_right (mul_le_mul_of_nonneg_left mass (by norm_num : (0:ℝ) ≤ 2)) ((n:ℝ)*T)

end ThermalCrystals.PhysicalBoundary
