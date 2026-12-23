module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Removing the cutoff
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ContDiff Topology

namespace ThermalCrystals.Ground

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A smooth bump equal to one on the unit ball and zero beyond radius two. -/
def cutoffBump : ContDiffBump (0 : E) :=
  ⟨1, 2, by norm_num, by norm_num⟩

/-- The reciprocal length of the expanding cutoff. -/
def cutoffScale (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

/-- A fixed smooth bump evaluated at a growing scale. -/
def gaussianGreenCutoff (n : ℕ) (x : E) : ℝ :=
  (cutoffBump (E := E)) (cutoffScale n • x)

omit [FiniteDimensional ℝ E] in
theorem gaussianGreenCutoff_smooth (n : ℕ) :
    ContDiff ℝ ∞ (gaussianGreenCutoff (E := E) n) := by
  exact (cutoffBump (E := E)).contDiff.comp (contDiff_const.smul contDiff_id)

theorem gaussianGreenCutoff_support (n : ℕ) :
    HasCompactSupport (gaussianGreenCutoff (E := E) n) := by
  exact (cutoffBump (E := E)).hasCompactSupport.comp_smul
    (c := cutoffScale n) (by unfold cutoffScale; positivity)

omit [FiniteDimensional ℝ E] in
private theorem gaussianGreenCutoff_value (n : ℕ) (x : E) :
    ‖gaussianGreenCutoff n x‖ ≤ 1 := by
  unfold gaussianGreenCutoff
  rw [Real.norm_of_nonneg (cutoffBump.nonneg)]
  exact cutoffBump.le_one

set_option maxHeartbeats 800000 in
private theorem gaussianGreenCutoff_direction_bound (e : E) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n x, ‖fderiv ℝ (gaussianGreenCutoff n) x e‖ ≤ D := by
  let φ : E → ℝ := (cutoffBump (E := E)).toFun
  let F : E → ℝ := fun x => ‖fderiv ℝ φ x‖
  have hs : ContDiff ℝ ∞ φ := cutoffBump.contDiff
  have hF : Continuous F := (hs.continuous_fderiv (by simp)).norm
  have hFc : HasCompactSupport F := ((cutoffBump (E := E)).hasCompactSupport.fderiv ℝ).norm
  obtain ⟨z, hz⟩ := hF.exists_forall_ge_of_hasCompactSupport hFc
  refine ⟨F z * ‖e‖, mul_nonneg (norm_nonneg _) (norm_nonneg _), fun n x => ?_⟩
  have hc : ‖cutoffScale n‖ ≤ 1 := by
    have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hsc : 0 ≤ cutoffScale n := inv_nonneg.mpr hp.le
    rw [Real.norm_of_nonneg hsc, cutoffScale, inv_le_one₀ hp]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  change ‖fderiv ℝ (fun y => φ (cutoffScale n • y)) x e‖ ≤ _
  rw [fderiv_comp_smul, smul_apply, norm_smul]
  calc
    _ ≤ ‖cutoffScale n‖ * (‖fderiv ℝ φ (cutoffScale n • x)‖ * ‖e‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ ≤ 1 * (‖fderiv ℝ φ (cutoffScale n • x)‖ * ‖e‖) :=
      mul_le_mul_of_nonneg_right hc (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ _ := by
      rw [one_mul]
      exact mul_le_mul_of_nonneg_right (hz (cutoffScale n • x)) (norm_nonneg e)

omit [FiniteDimensional ℝ E] in
private theorem gaussianGreenCutoff_eventually (x : E) :
    ∀ᶠ n in atTop, gaussianGreenCutoff n x = 1 ∧
      fderiv ℝ (gaussianGreenCutoff n) x = 0 := by
  have hu : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hs : Tendsto cutoffScale atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hu
  have h := (hs.smul_const x)
  simp only [zero_smul] at h
  filter_upwards [h.eventually (Metric.ball_mem_nhds (0 : E) (cutoffBump (E := E)).rIn_pos)]
    with n hn
  have hlocal := (cutoffBump (E := E)).eventuallyEq_one_of_mem_ball hn
  refine ⟨hlocal.eq_of_nhds, ?_⟩
  change fderiv ℝ (fun y : E => (cutoffBump (E := E)) (cutoffScale n • y)) x = 0
  rw [fderiv_comp_smul, hlocal.fderiv_eq (𝕜 := ℝ)]
  simp

variable [MeasurableSpace E] [BorelSpace E]

/-- An integration identity that holds with every cutoff holds without it, if the three integrands
are integrable. -/
theorem gaussianGreenCutoff_remove {μ : Measure E} {a b c : E → ℝ}
    (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ) (e : E)
    (h : ∀ n, (∫ x, gaussianGreenCutoff n x * a x -
          fderiv ℝ (gaussianGreenCutoff n) x e * c x ∂μ) =
        ∫ x, gaussianGreenCutoff n x * b x ∂μ) :
    (∫ x, a x ∂μ) = ∫ x, b x ∂μ := by
  obtain ⟨D, _, hbound⟩ := gaussianGreenCutoff_direction_bound e
  have hχ (n : ℕ) := gaussianGreenCutoff_smooth (E := E) n
  have hleft : Tendsto (fun n => ∫ x, gaussianGreenCutoff n x * a x -
      fderiv ℝ (gaussianGreenCutoff n) x e * c x ∂μ) atTop (𝓝 (∫ x, a x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖a x‖ + D * ‖c x‖)
    · intro n
      refine ((hχ n).continuous.aestronglyMeasurable.mul ha.aestronglyMeasurable).sub
        (Continuous.aestronglyMeasurable ?_ |>.mul hc.aestronglyMeasurable)
      exact (ContinuousLinearMap.apply ℝ ℝ e).continuous.comp ((hχ n).continuous_fderiv (by simp))
    · exact ha.norm.add (hc.norm.const_mul D)
    · intro n
      filter_upwards [] with x
      calc
        ‖gaussianGreenCutoff n x * a x - fderiv ℝ (gaussianGreenCutoff n) x e * c x‖ ≤
            ‖gaussianGreenCutoff n x‖ * ‖a x‖ +
              ‖fderiv ℝ (gaussianGreenCutoff n) x e‖ * ‖c x‖ := by
          simpa only [norm_mul] using norm_sub_le
            (gaussianGreenCutoff n x * a x) (fderiv ℝ (gaussianGreenCutoff n) x e * c x)
        _ ≤ _ := by
          simpa only [one_mul] using add_le_add
            (mul_le_mul_of_nonneg_right (gaussianGreenCutoff_value n x) (norm_nonneg (a x)))
            (mul_le_mul_of_nonneg_right (hbound n x) (norm_nonneg (c x)))
    · filter_upwards [] with x
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [gaussianGreenCutoff_eventually x] with n hn
      simp [hn.1, hn.2]
  have hright : Tendsto (fun n => ∫ x, gaussianGreenCutoff n x * b x ∂μ)
      atTop (𝓝 (∫ x, b x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖b x‖)
    · exact fun n => (hχ n).continuous.aestronglyMeasurable.mul hb.aestronglyMeasurable
    · exact hb.norm
    · intro n
      filter_upwards [] with x
      simpa only [norm_mul, one_mul] using
        mul_le_mul_of_nonneg_right (gaussianGreenCutoff_value n x) (norm_nonneg (b x))
    · filter_upwards [] with x
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [gaussianGreenCutoff_eventually x] with n hn
      simp [hn.1]
  exact tendsto_nhds_unique hleft (hright.congr (fun n => (h n).symm))

end ThermalCrystals.Ground
