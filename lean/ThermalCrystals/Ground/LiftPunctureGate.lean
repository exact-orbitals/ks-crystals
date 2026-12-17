import ThermalCrystals.Ground.LiftChartCutoff
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! # Smooth radial cutoffs approaching the puncture in the lifted energy space -/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology ContDiff InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity

private def unitBump : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩

/-- The gate is smooth in every dimension, including at the centre. -/
def punctureGate {n : ℕ} (m : ℕ) (x : Space n) : ℝ := 1-unitBump ((m:ℝ)*‖x‖^2)

theorem punctureGate_smooth {n : ℕ} (m : ℕ) : ContDiff ℝ ∞ (punctureGate (n:=n) m) :=
  contDiff_const.sub (unitBump.contDiff.comp (contDiff_const.mul (contDiff_norm_sq ℝ)))

private theorem zero_germ {n : ℕ} (m : ℕ) : punctureGate (n:=n) m =ᶠ[𝓝 0] fun _ => 0 := by
  have c : Continuous (fun x : Space n => (m:ℝ)*‖x‖^2) := by fun_prop
  have h := (unitBump.eventuallyEq_one_of_mem_ball (x:=0) (by simp [unitBump])).comp_tendsto
    (show Tendsto (fun x : Space n => (m:ℝ)*‖x‖^2) (𝓝 0) (𝓝 0) by simpa using c.tendsto 0)
  exact h.mono fun x hx => sub_eq_zero.mpr hx.symm

private theorem one_germ {n : ℕ} (m : ℕ) (x : Space n) (hx : 2<(m:ℝ)*‖x‖^2) :
    punctureGate m =ᶠ[𝓝 x] fun _ => 1 := by
  have c : Continuous (fun x : Space n => (m:ℝ)*‖x‖^2) := by fun_prop
  filter_upwards [(c.continuousAt (x:=x)).eventually (lt_mem_nhds hx)] with y hy
  change 1-unitBump _=1
  rw [unitBump.zero_of_le_dist (by simpa [unitBump,Real.dist_eq,abs_of_nonneg (by positivity : 0≤(m:ℝ)*‖y‖^2)] using hy.le),sub_zero]

theorem punctureGate_eventually {n : ℕ} {x : Space n} (hx : x≠0) :
    ∀ᶠ m : ℕ in atTop, punctureGate m =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨M,hM⟩ := exists_nat_gt (2/‖x‖^2)
  filter_upwards [eventually_ge_atTop M] with m hm
  apply one_germ
  exact (div_lt_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hx))).mp
    (hM.trans_le (by exact_mod_cast hm))

/-- The derivative costs one inverse radius, with a constant independent of
dimension, cutoff scale, and test direction. -/
theorem punctureGate_derivative_bound :
    ∃ C : ℝ, 0≤C ∧ ∀ (n m : ℕ) (x v : Space n), x≠0 →
      |fderiv ℝ (punctureGate m) x v| ≤ C*‖x‖⁻¹*‖v‖ := by
  have sm : ContDiff ℝ ∞ (⇑unitBump) := unitBump.contDiff
  obtain ⟨B,b⟩ := (unitBump.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous (sm.continuous_fderiv (by simp))
  have b0 := (norm_nonneg _).trans (b 0)
  refine ⟨4*B,by positivity,?_⟩
  intro n m x v hx
  by_cases far : 2<(m:ℝ)*‖x‖^2
  · rw [(one_germ m x far).fderiv_eq]
    simp only [fderiv_fun_const]
    positivity
  let p := fun x : Space n => (m:ℝ)*‖x‖^2
  have dp := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_smul (m:ℝ)
  have dg := ((sm.differentiable (by simp) (p x)).hasFDerivAt.comp x dp).const_sub (1:ℝ)
  have formula : fderiv ℝ (punctureGate m) x v =
      -(fderiv ℝ (⇑unitBump) (p x) ((m:ℝ) • ((2:ℝ) • inner ℝ x v))) := by
    change (fderiv ℝ (fun q => 1-(⇑unitBump ∘ p) q) x) v = _
    rw [dg.fderiv]
    simp only [neg_apply,ContinuousLinearMap.comp_apply,smul_apply,
      add_apply,innerSL_apply_apply,two_smul]
  have hnorm : ‖(2 : ℝ) • inner ℝ x v‖ ≤ 2*(‖x‖*‖v‖) := by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : 0≤(2:ℝ))]
    exact mul_le_mul_of_nonneg_left (norm_inner_le_norm x v) (by norm_num)
  have hscale : (m:ℝ)*‖x‖ ≤ 2*‖x‖⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ (norm_pos_iff.mpr hx)]
    simpa only [mul_assoc,←sq] using le_of_not_gt far
  rw [formula,abs_neg,←Real.norm_eq_abs]
  calc _ ≤ B*‖(m:ℝ) • ((2:ℝ) • inner ℝ x v)‖ :=
             ((fderiv ℝ (⇑unitBump) (p x)).le_opNorm _).trans (mul_le_mul_of_nonneg_right (b _) (norm_nonneg _))
       _ ≤ B*((m:ℝ)*(2*(‖x‖*‖v‖))) := by
             rw [norm_smul,Real.norm_of_nonneg (by positivity : 0≤(m:ℝ))]
             gcongr
       _ ≤ 4*B*‖x‖⁻¹*‖v‖ := by
             calc _ = 2*B*((m:ℝ)*‖x‖)*‖v‖ := by ring
                  _ ≤ 2*B*(2*‖x‖⁻¹)*‖v‖ := by gcongr
                  _ = _ := by ring

end ThermalCrystals.Ground.LiftRegularity
