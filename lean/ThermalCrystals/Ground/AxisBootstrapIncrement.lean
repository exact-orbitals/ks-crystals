module

public import ThermalCrystals.Ground.AxisBootstrapSmoothing

/-! # Cartesian jet increments from the two-pole source -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter Function
open scoped Topology ContDiff
namespace ThermalCrystals.Ground.AxisBootstrap

/-- The derivatives of two consecutive averages differ by an average of the Poisson source. -/
theorem WeakPoissonOn.jet_difference {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {Ω : Set (Chart d)} {u f : Chart d → E}
    (hpde : WeakPoissonOn Ω u f) (hu : IntegrableOn u Ω) (hf : IntegrableOn f Ω)
    {a : ℝ} (ha : 0<a) {w : Chart d} (hball : ball w (2*a⁻¹) ⊆ Ω) (k : ℕ) :
    a^2 • (iteratedFDeriv ℝ k (average Ω (kernel d) a u) w -
      iteratedFDeriv ℝ k (average Ω (kernel d) (2*a) u) w) =
      (-2:ℝ) • iteratedFDeriv ℝ k (average Ω (differenceTest d) a f) w := by
  have he : (fun x => a^2 • (average Ω (kernel d) a u x - average Ω (kernel d) (2*a) u x)) =ᶠ[𝓝 w]
      (fun x => (-2:ℝ) • average Ω (differenceTest d) a f x) := by
    filter_upwards [ball_mem_nhds w (inv_pos.mpr ha)] with x hx
    exact hpde.average_difference hu ha ((closedBall_subset_ball' (by linarith [mem_ball.mp hx])).trans hball)
  have h₁ := (average_smooth (kernel_smooth d) (kernel_compact d) hu ha.le).of_le (by simp : (k:ℕ∞ω)≤∞)
  have h₂ := (average_smooth (kernel_smooth d) (kernel_compact d) hu
    (a := 2*a) (by positivity)).of_le (by simp : (k:ℕ∞ω)≤∞)
  have h₃ := (average_smooth (differenceTest_smooth d) (differenceTest_compact d) hf ha.le).of_le
    (by simp : (k:ℕ∞ω)≤∞)
  have key := (he.iteratedFDeriv ℝ k).eq_of_nhds
  simpa only [iteratedFDeriv_const_smul_apply' (h₁.sub h₂).contDiffAt,
    iteratedFDeriv_const_smul_apply' h₃.contDiffAt,fun_iteratedFDeriv_sub_apply
      h₁.contDiffAt h₂.contDiffAt] using key

/-- The difference of two consecutive smoothed jets is bounded by the local integral of the source.
-/
theorem WeakPoissonOn.jet_difference_bound {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {Ω : Set (Chart d)} {u f : Chart d → E}
    (hpde : WeakPoissonOn Ω u f) (hu : IntegrableOn u Ω) (hf : IntegrableOn f Ω)
    {a : ℝ} (ha : 0<a) {w : Chart d} (hball : ball w (2*a⁻¹) ⊆ Ω) (k : ℕ) :
    a^2*‖iteratedFDeriv ℝ k (average Ω (kernel d) a u) w -
      iteratedFDeriv ℝ k (average Ω (kernel d) (2*a) u) w‖ ≤
      2*(a^(dimension d+k)*jetBound (differenceTest d) k)*
        ∫ z in ball w (2*a⁻¹), ‖f z‖ := by
  have h := congrArg norm (hpde.jet_difference hu hf ha hball k)
  simp only [norm_smul,Real.norm_of_nonneg (sq_nonneg a),norm_neg,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2)] at h
  rw [h,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have H := average_jet_bound (differenceTest_smooth d) (differenceTest_compact d)
    (fun _ => differenceTest_zero) hf ha k w
  rw [Measure.restrict_restrict_of_subset hball] at H
  exact H

end ThermalCrystals.Ground.AxisBootstrap
