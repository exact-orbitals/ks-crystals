module

public import ThermalCrystals.Ground.MultiplierMoments

/-! # Smooth cutoff tests for the spectator-field moment estimate -/

@[expose] public noncomputable section
open Set Metric MeasureTheory Filter
open scoped ContDiff
namespace ThermalCrystals.Ground.ColumnRegularity

/-- A fixed smooth scalar bump with inner radius one and outer radius two. -/
def fieldBump : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

/-- A compact smooth surrogate of `exp(n s/2)` in the logarithmic field or count variable. -/
def momentFactor (T n : ℕ) (s : ℝ) : ℝ :=
  fieldBump (s/((T:ℝ)+1)) * Real.exp ((n:ℝ)*s/2)

theorem momentFactor_smooth (T n : ℕ) : ContDiff ℝ ∞ (momentFactor T n) := by
  apply (fieldBump.contDiff.comp (contDiff_id.div_const _)).mul
  fun_prop

theorem momentFactor_compact (T n : ℕ) : HasCompactSupport (momentFactor T n) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℝ) (2*(T+1:ℝ)))
  intro s hs
  by_contra h
  have hp : 0 < (T:ℝ)+1 := by positivity
  have h' : 2*((T:ℝ)+1) ≤ |s| := le_of_lt (lt_of_not_ge (by simpa [mem_closedBall,Real.dist_eq] using h))
  apply hs
  have hz := fieldBump.zero_of_le_dist (x := s/((T:ℝ)+1)) (by
    change 2 ≤ dist _ (0:ℝ)
    simp only [Real.dist_eq,sub_zero,abs_div,abs_of_pos hp]
    exact (le_div_iff₀ hp).mpr h')
  simp [momentFactor,hz]

theorem momentFactor_on_core {s : ℝ} (n T : ℕ) (hs : 0 ≤ s) (ht : s ≤ T) :
    momentFactor T n s = Real.exp ((n:ℝ)*s/2) := by
  have hp : 0 < (T:ℝ)+1 := by positivity
  have h := fieldBump.one_of_mem_closedBall (x := s/((T:ℝ)+1)) (by
    change s / ((T:ℝ)+1) ∈ closedBall 0 1
    rw [mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg hs hp.le),div_le_one hp]
    linarith)
  simp [momentFactor,h]

theorem momentFactor_abs_le (T n : ℕ) (s : ℝ) :
    |momentFactor T n s| ≤ Real.exp ((n:ℝ)*s/2) := by
  rw [momentFactor, abs_mul, Real.abs_exp, abs_of_nonneg fieldBump.nonneg]
  exact mul_le_of_le_one_left (Real.exp_pos _).le fieldBump.le_one

/-- The derivative bound is uniform in the cutoff radius. After composition with `log ⟨M⟩`
and `log S` its squared cost is a lower field moment times at most one additional count. -/
theorem momentFactor_deriv_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ n T s,
    |deriv (momentFactor T n) s| ≤ (C + (n:ℝ)/2) * Real.exp ((n:ℝ)*s/2) := by
  have hdiff : ContDiff ℝ ∞ (fieldBump : ℝ → ℝ) := fieldBump.contDiff
  obtain ⟨D,hd⟩ := fieldBump.hasCompactSupport.deriv.exists_bound_of_continuous
    (hdiff.continuous_deriv (by simp))
  have hD : 0 ≤ D := (norm_nonneg _).trans (hd 0)
  refine ⟨D,hD,fun n T s => ?_⟩
  have hA := (hdiff.differentiable (by simp) _).hasDerivAt.comp s
    ((hasDerivAt_id s).div_const ((T:ℝ)+1))
  have hE := ((((hasDerivAt_id s).const_mul (n:ℝ)).div_const 2).exp)
  have heq : deriv (momentFactor T n) s =
      (deriv (fun x : ℝ => fieldBump x) (s/((T:ℝ)+1)) * (1/((T:ℝ)+1))) * Real.exp ((n:ℝ)*s/2) +
        fieldBump (s/((T:ℝ)+1)) * (Real.exp ((n:ℝ)*s/2) * ((n:ℝ)/2)) := by
    convert (hA.mul hE).deriv using 1
    · rfl
    · simp
  rw [heq]
  have hT : |1/((T:ℝ)+1)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ 1/((T:ℝ)+1)),div_le_one (by positivity)]
    linarith
  calc |_ + _| ≤ |_| + |_| := abs_add_le _ _
    _ ≤ D * Real.exp ((n:ℝ)*s/2) + Real.exp ((n:ℝ)*s/2) * ((n:ℝ)/2) := by
      simp only [abs_mul,Real.abs_exp, abs_of_nonneg (show 0 ≤ (n:ℝ)/2 by positivity)]
      apply add_le_add
      · apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact (mul_le_of_le_one_right (abs_nonneg _) hT).trans (hd _)
      · rw [abs_of_nonneg fieldBump.nonneg]
        exact mul_le_of_le_one_left (by positivity) fieldBump.le_one
    _ = _ := by ring

end ThermalCrystals.Ground.ColumnRegularity
