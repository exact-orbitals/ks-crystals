import ThermalCrystals.BoxModeCounting
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Elementary one-dimensional sine orthogonality for the box modes. -/
open MeasureTheory
noncomputable section
namespace ThermalCrystals

/-- Integer cosine frequencies have zero mean except at frequency zero. -/
theorem box_cos_int_integral (m : ℤ) :
    (∫ x in (0 : ℝ)..1, Real.cos ((m : ℝ) * Real.pi * x)) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst m
    simp
  · rw [intervalIntegral.integral_comp_mul_left (f := Real.cos)
      (mul_ne_zero (Int.cast_ne_zero.mpr hm) Real.pi_ne_zero)]
    simp [integral_cos, Real.sin_int_mul_pi, hm]

/-- Raw tensor factors are orthogonal on the unit interval. -/
theorem box_sin_unit_orthogonality (k l : ℕ) :
    (∫ x in (0 : ℝ)..1, Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * x) *
      Real.sin (((l + 1 : ℕ) : ℝ) * Real.pi * x)) = if k = l then 1 / 2 else 0 := by
  have he (x : ℝ) :
      Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * x) *
        Real.sin (((l + 1 : ℕ) : ℝ) * Real.pi * x) =
      (Real.cos (((k : ℤ) - l : ℤ) * Real.pi * x) -
        Real.cos (((k : ℤ) + l + 2 : ℤ) * Real.pi * x)) / 2 := by
    rw [show (((k : ℤ) - l : ℤ) : ℝ) * Real.pi * x =
      (((k + 1 : ℕ) : ℝ) * Real.pi * x) - (((l + 1 : ℕ) : ℝ) * Real.pi * x) by push_cast; ring]
    rw [show (((k : ℤ) + l + 2 : ℤ) : ℝ) * Real.pi * x =
      (((k + 1 : ℕ) : ℝ) * Real.pi * x) + (((l + 1 : ℕ) : ℝ) * Real.pi * x) by push_cast; ring]
    rw [Real.cos_sub, Real.cos_add]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  rw [box_cos_int_integral, box_cos_int_integral]
  have hs : (k : ℤ) + l + 2 ≠ 0 := by omega
  rw [if_neg hs]
  by_cases h : k = l
  · subst l
    simp
  · have hd : (k : ℤ) - l ≠ 0 := by omega
    simp [hd, h]

/-- The affine interval scaling, before the normalization factor. -/
theorem box_sin_interval_orthogonality (a L : ℝ) (hL : 0 < L) (k l : ℕ) :
    (∫ x in a..(a + L), Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * ((x - a) / L)) *
      Real.sin (((l + 1 : ℕ) : ℝ) * Real.pi * ((x - a) / L))) =
      if k = l then L / 2 else 0 := by
  let f : ℝ → ℝ := fun x => Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * x) *
      Real.sin (((l + 1 : ℕ) : ℝ) * Real.pi * x)
  have he (x : ℝ) : (x - a) / L = x / L - a / L := by ring
  simp_rw [he]
  change (∫ x in a..a + L, f (x / L - a / L)) = _
  rw [intervalIntegral.integral_comp_div_sub f hL.ne' (a / L)]
  have hb : (a + L) / L - a / L = 1 := by field_simp; ring
  rw [sub_self, hb]
  dsimp [f]
  rw [box_sin_unit_orthogonality]
  split_ifs <;> simp_all <;> ring

/-- Normalized one-dimensional sine, extended by zero outside its interval. -/
def boxSine1D (a L : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (Set.Ioo a (a + L)).indicator (fun x => Real.sqrt (2 / L) *
    Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * ((x - a) / L))) x

theorem boxSine1D_measurable (a L : ℝ) (k : ℕ) : Measurable (boxSine1D a L k) := by
  apply Measurable.indicator _ measurableSet_Ioo
  fun_prop

/-- The zero-extended interval modes belong to actual Lebesgue `L²`. -/
theorem boxSine1D_memLp (a L : ℝ) (hL : 0 < L) (k : ℕ) :
    MemLp (boxSine1D a L k) 2 (volume : Measure ℝ) := by
  unfold boxSine1D
  rw [memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet]
  haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Ioo a (a + L))) :=
    ⟨by simp [Real.volume_Ioo]⟩
  apply MemLp.of_bound (by apply Continuous.aestronglyMeasurable; fun_prop) (Real.sqrt (2 / L))
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.sqrt_nonneg _)).trans_eq (mul_one _)

/-- The actual Lebesgue inner products of normalized zero-extended modes. -/
theorem boxSine1D_orthonormal (a L : ℝ) (hL : 0 < L) (k l : ℕ) :
    (∫ x : ℝ, boxSine1D a L k x * boxSine1D a L l x) = if k = l then 1 else 0 := by
  have hq : 0 ≤ 2 / L := by positivity
  have he : (fun x => boxSine1D a L k x * boxSine1D a L l x) =
      (Set.Ioo a (a + L)).indicator (fun x => (2 / L) *
        (Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * ((x - a) / L)) *
         Real.sin (((l + 1 : ℕ) : ℝ) * Real.pi * ((x - a) / L)))) := by
    ext x
    by_cases hx : x ∈ Set.Ioo a (a + L)
    · simp only [boxSine1D, Set.indicator_of_mem hx]
      calc
        _ = Real.sqrt (2 / L) ^ 2 *
          (Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * ((x - a) / L)) *
           Real.sin (((l + 1 : ℕ) : ℝ) * Real.pi * ((x - a) / L))) := by ring
        _ = _ := by rw [Real.sq_sqrt hq]
    · simp [boxSine1D, hx]
  rw [he, integral_indicator measurableSet_Ioo, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : a ≤ a + L),
    box_sin_interval_orthogonality a L hL k l]
  split_ifs <;> first | rfl | (field_simp [hL.ne'] <;> ring)

/-- Nonzero unit-interval mode, with exact endpoint trace zero. -/
theorem boxSine1D_probe : boxSine1D 0 1 0 (1 / 2) ^ 2 = 2 ∧
    boxSine1D 0 1 0 0 = 0 ∧ boxSine1D 0 1 0 1 = 0 := by
  have hs : Real.sin (Real.pi * (1 / 2)) = 1 := by
    convert Real.sin_pi_div_two using 1 <;> ring
  norm_num [boxSine1D, hs, Real.sq_sqrt]

end ThermalCrystals
