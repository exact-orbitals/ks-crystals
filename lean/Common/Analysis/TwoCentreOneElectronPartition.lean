import Common.Analysis.ProbeHydrogen

/-! # Shared analysis lemmas: TwoCentreOneElectronPartition

Declarations used by more than one library. Their names keep the namespace in which
they were first stated. -/

open MeasureTheory Filter Topology Set Real
open scoped ContDiff InnerProductSpace

noncomputable section

namespace TwoCentre.OneElectronPartition

open RealAnalysis.C2WeakGradient

/-- Fixed bump: one on `[-1/4,1/4]`, zero outside `(-1/2,1/2)`. -/
def bump : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- The normalization of the transition. -/
def mass : ℝ := ∫ t in (-1 : ℝ)..1, bump t

theorem mass_lower : (1 / 2 : ℝ) ≤ mass := by
  have he : (∫ t in (-1 / 4 : ℝ)..(1 / 4), bump t) = 1 / 2 := by
    have h := intervalIntegral.integral_congr (a := (-1 / 4 : ℝ)) (b := 1 / 4)
      (μ := volume) (f := (bump : ℝ → ℝ)) (g := fun _ => (1 : ℝ)) (fun t ht => ?_)
    · norm_num at h ⊢
      exact h
    · apply bump.one_of_mem_closedBall
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      rw [Set.uIcc_of_le (by norm_num)] at ht
      change |t| ≤ (1 / 4 : ℝ)
      exact abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
  rw [← he]
  exact intervalIntegral.integral_mono_interval (by norm_num) (by norm_num) (by norm_num)
    (Eventually.of_forall fun t => bump.nonneg) (bump.continuous.intervalIntegrable _ _)

theorem mass_pos : 0 < mass := lt_of_lt_of_le (by norm_num) mass_lower

/-- Normalized smooth primitive, equal to zero on the left and one on the right. -/
def step (t : ℝ) : ℝ := (∫ s in (-1 : ℝ)..t, bump s) / mass

/-- The transition angle at half-separation `D`. -/
def angle (D : ℝ) (x : R3) : ℝ := (π / 2) * step (2 * x 2 / D)

/-- The partition piece at the positive nucleus. -/
def plus (D : ℝ) (x : R3) : ℝ := Real.sin (angle D x)

/-- The partition piece at the negative nucleus. -/
def minus (D : ℝ) (x : R3) : ℝ := Real.cos (angle D x)

end TwoCentre.OneElectronPartition
