import ThermalCrystals.Ground.DyadicAssemblyRates

/-! # Smooth cutoffs whose transition is precisely one physical dyadic shell -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff Topology
namespace ThermalCrystals.Ground.DyadicAssembly

private def bump (n : ℕ) : ContDiffBump (0 : Space n) := ⟨1/2,1,by norm_num,by norm_num⟩

private def dilation (n : ℕ) (t : ℝ) : Space n →L[ℝ] Space n := t⁻¹ • ContinuousLinearMap.id ℝ _

private theorem dilation_apply (n : ℕ) (t : ℝ) (x : Space n) : dilation n t x = t⁻¹ • x := by
  simp [dilation]

private theorem norm_dilation (n : ℕ) {t : ℝ} (ht : 0 < t) (x : Space n) :
    ‖dilation n t x‖ = ‖x‖/t := by rw [dilation_apply,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht.le),div_eq_inv_mul]

def cutoff (n : ℕ) (R : ℝ) (m : ℕ) (x : Space n) : ℝ :=
  1 - bump n (dilation n (dyadicShellRadius R m) x)

theorem cutoff_smooth (n : ℕ) (R : ℝ) (m : ℕ) : ContDiff ℝ ∞ (cutoff n R m) :=
  contDiff_const.sub ((bump n).contDiff.comp (dilation n _).contDiff)

theorem cutoff_zero_near (n : ℕ) (R : ℝ) (m : ℕ) : cutoff n R m =ᶠ[𝓝 0] 0 := by
  let L := dilation n (dyadicShellRadius R m)
  have lt : Tendsto L (𝓝 0) (𝓝 0) := by simpa only [map_zero] using L.continuous.tendsto (0 : Space n)
  filter_upwards [lt.eventually (bump n).eventuallyEq_one] with x hx
  simp [cutoff,show bump n (L x) = 1 from hx,L] at *

private theorem cutoff_derivative (n : ℕ) (R : ℝ) (m : ℕ) (v x : Space n) :
    fderiv ℝ (cutoff n R m) x v =
    -(fderiv ℝ (bump n) (dilation n (dyadicShellRadius R m) x) (dilation n (dyadicShellRadius R m) v)) := by
  let L := dilation n (dyadicShellRadius R m)
  have der := (hasFDerivAt_const (1:ℝ) x).sub
    ((((bump n).contDiff : ContDiff ℝ ∞ (bump n : Space n → ℝ)).differentiable (by simp)).differentiableAt.hasFDerivAt.comp x L.hasFDerivAt)
  change (fderiv ℝ ((fun _ : Space n => (1:ℝ)) - (bump n : Space n → ℝ) ∘ L) x) v = _
  rw [der.fderiv]
  simp [L]

theorem cutoff_derivative_support (n : ℕ) {R : ℝ} (hR : 0 < R) (m : ℕ) (v x : Space n)
    (hx : x ∉ dyadicShell n R m) : fderiv ℝ (cutoff n R m) x v = 0 := by
  let t := dyadicShellRadius R m
  have ht : 0 < t := dyadicShellRadius_pos hR m
  rw [cutoff_derivative]
  suffices h : fderiv ℝ (bump n) (dilation n t x) = 0 by simp [t] at h; simp [h]
  by_cases hsmall : ‖x‖ < t/2
  · have mem : dilation n t x ∈ ball (0 : Space n) (bump n).rIn := by
      rw [mem_ball_zero_iff,norm_dilation n ht]
      change ‖x‖ / t < 1 / 2
      exact (div_lt_iff₀ ht).mpr (by linarith)
    rw [((bump n).eventuallyEq_one_of_mem_ball mem).fderiv_eq]
    exact fderiv_const_apply _
  · have hbig : t < ‖x‖ := lt_of_not_ge (fun h => hx ⟨by simpa only [dyadicShellRadius_succ] using le_of_not_gt hsmall,h⟩)
    apply fderiv_of_notMem_tsupport ℝ
    rw [(bump n).tsupport_eq,mem_closedBall_zero_iff,norm_dilation n ht]
    change ¬ ‖x‖/t ≤ 1
    exact not_le.mpr ((one_lt_div ht).mpr hbig)

theorem cutoff_derivative_bound (n : ℕ) {R : ℝ} (hR : 0 < R) (v : Space n) :
    ∃ A ≥ (0:ℝ), ∀ m x, |fderiv ℝ (cutoff n R m) x v| ≤ A/dyadicShellRadius R m := by
  obtain ⟨B,bnd⟩ := ((bump n).hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (((bump n).contDiff : ContDiff ℝ ∞ (bump n : Space n → ℝ)).continuous_fderiv (by simp))
  have hB : 0 ≤ B := (norm_nonneg _).trans (bnd 0)
  refine ⟨B*‖v‖,mul_nonneg hB (norm_nonneg _),fun m x => ?_⟩
  let t := dyadicShellRadius R m
  let L := dilation n t
  rw [cutoff_derivative,abs_neg,← Real.norm_eq_abs]
  calc
    _ ≤ ‖fderiv ℝ (bump n) (L x)‖*‖L v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ B*‖L v‖ := mul_le_mul_of_nonneg_right (bnd _) (norm_nonneg _)
    _ = _ := by rw [show ‖L v‖ = ‖v‖/t from norm_dilation n (dyadicShellRadius_pos hR m) v]; ring

theorem cutoff_integral_tendsto {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 < R)
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {u : Space n → H} (hu : Integrable u) :
    Tendsto (fun m => ∫ x, cutoff n R m x • u x) atTop (𝓝 (∫ x, u x)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => ‖u x‖)
    (fun m => (cutoff_smooth n R m).continuous.aestronglyMeasurable.smul hu.aestronglyMeasurable) hu.norm
  · intro m
    apply ae_of_all
    intro x
    change ‖cutoff n R m x • u x‖ ≤ ‖u x‖
    rw [norm_smul,Real.norm_eq_abs,cutoff,abs_of_nonneg (sub_nonneg.mpr (bump n).le_one)]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (bump n).nonneg)
  · have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    have hnul : ∀ᵐ x : Space n, x ≠ 0 := measure_eq_zero_iff_ae_notMem.mp (measure_singleton (μ := volume) 0)
    filter_upwards [hnul] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [(dyadicShellRadius_tendsto R).eventually_lt_const (norm_pos_iff.mpr hx)] with m hm
    have enough_dist : (bump n).rOut ≤ dist (dilation n (dyadicShellRadius R m) x) 0 := by
      rw [dist_zero_right,norm_dilation n (dyadicShellRadius_pos hR m)]
      exact (one_le_div (dyadicShellRadius_pos hR m)).mpr hm.le
    simp [cutoff,(bump n).zero_of_le_dist enough_dist]

end ThermalCrystals.Ground.DyadicAssembly
