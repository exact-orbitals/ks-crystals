module

public import ThermalCrystals.ForceBalanceShortKernel
public import Common.Analysis.Cutoff
public import ThermalCrystals.EuclideanCalculus

/-! # The short-range kernel with a cutoff near zero

The short-range kernel is set to zero smoothly in a small ball around the origin. The cut-off
kernels are smooth, and they and their gradients are bounded by `1/|x|` and `C/|x|²`, uniformly in
the radius of the ball. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff Convolution
namespace ThermalCrystals.ForceBalance

/-- The short-range kernel times a cutoff that vanishes near the origin. -/
def shortCutoff (η : Phys → ℝ) (r : ℝ) (x : Phys) : ℝ :=
  (1 - CoulombSystems.chiR r x) * shortKernel η x

private theorem short_smooth_off {a : ℝ} {η : Phys → ℝ} (hη : GreenSmear a η) {x : Phys} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (shortKernel η) x := by
  have hloc : LocallyIntegrable greenBareCoulomb volume := by
    refine locallyIntegrable_of_norm_le_rpow (C:=1) (α:=1)
      (by norm_num [Phys]) (by norm_num [Phys]) ?_ measurable_norm.inv.aestronglyMeasurable
    exact .of_forall (fun x => by simp [greenBareCoulomb,Real.rpow_neg_one])
  have hρ := greenDoubleSmear_data hη
  have hc := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Phys) (2*a))
    (hρ.support_ball.trans ball_subset_closedBall)
  exact ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).sub
    (hc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hloc hρ.smooth).contDiffAt

private theorem shortCutoff_eq_zero_near (η : Phys → ℝ) {r : ℝ} (hr : 0 < r) :
    shortCutoff η r =ᶠ[𝓝 (0:Phys)] fun _ => 0 := by
  filter_upwards [Metric.ball_mem_nhds (0:Phys) hr] with y hy
  simp [shortCutoff,CoulombSystems.chiR_eq_one hr (show ‖y‖ < r by simpa [Metric.mem_ball] using hy).le]

/-- The cut-off kernel is smooth. -/
theorem shortCutoff_smooth {a : ℝ} {η : Phys → ℝ} (hη : GreenSmear a η) {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ ∞ (shortCutoff η r) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x=0
  · subst x
    exact contDiffAt_const.congr_of_eventuallyEq (shortCutoff_eq_zero_near η hr)
  exact (contDiffAt_const.sub CoulombSystems.chiR_contDiff.contDiffAt).mul (short_smooth_off hη hx)

private theorem chiR_outside {r : ℝ} (hr : 0 < r) {x : Phys} (hx : 2*r < ‖x‖) :
    CoulombSystems.chiR r =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [(continuous_norm.continuousAt (x:=x)).tendsto (Ioi_mem_nhds hx)] with y hy
  exact CoulombSystems.chiR_eq_zero hr hy.le

private theorem shortCutoff_outside (η : Phys → ℝ) {r : ℝ} (hr : 0 < r) {x : Phys} (hx : 2*r < ‖x‖) :
    shortCutoff η r =ᶠ[𝓝 x] shortKernel η := by
  filter_upwards [chiR_outside hr hx] with y hy
  simp [shortCutoff,hy]

/-- At every point other than the origin the cut-off kernel and its gradient agree with the kernel
and its gradient for small radii. -/
theorem shortCutoff_eventual (η : Phys → ℝ) {x : Phys} (hx : x ≠ 0) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, shortCutoff η r x = shortKernel η x ∧
      fderiv ℝ (shortCutoff η r) x = fderiv ℝ (shortKernel η) x := by
  have h := Iio_mem_nhds (show (0:ℝ) < ‖x‖/2 by positivity)
  filter_upwards [nhdsWithin_le_nhds h,self_mem_nhdsWithin] with r hr h0
  have e := shortCutoff_outside η h0 (show 2*r < ‖x‖ by change r < ‖x‖/2 at hr; linarith)
  exact ⟨e.eq_of_nhds,e.fderiv_eq⟩

/-- The cut-off kernel is at most `1/|x|`. -/
theorem shortCutoff_size {a : ℝ} {η : Phys → ℝ}
    (hη : GreenSmear a η) (r : ℝ) {x : Phys} (hx : x ≠ 0) :
    ‖shortCutoff η r x‖ ≤ ‖x‖⁻¹ := by
  have h := shortKernel_bounds hη hx
  rw [shortCutoff,norm_mul,Real.norm_of_nonneg (sub_nonneg.mpr (CoulombSystems.chiR_le_one _ _)),
    Real.norm_of_nonneg h.1]
  exact (mul_le_of_le_one_left h.1 (by linarith [CoulombSystems.chiR_nonneg r x])).trans h.2

private theorem chiR_gradient :
    ∃ C ≥ 0, ∀ {r : ℝ}, 0 < r → ∀ x : Phys, ‖fderiv ℝ (CoulombSystems.chiR r) x‖ ≤ C/r := by
  obtain ⟨C,hC⟩ := CoulombSystems.chiR_gradient_bound
  have base (y : Phys) : ‖fderiv ℝ (CoulombSystems.chiR 1) y‖ ≤ C := by
    simpa only [gradient,LinearIsometryEquiv.norm_map,div_one] using hC 1 le_rfl y
  refine ⟨C,(norm_nonneg _).trans (base 0),?_⟩
  intro r hr x
  have changeScale : CoulombSystems.chiR r = fun y => CoulombSystems.chiR 1 (r⁻¹ • y) := by
    funext y
    simp [CoulombSystems.chiR]
  rw [changeScale,fderiv_comp_smul,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (base _) (inv_nonneg.mpr hr.le)

/-- The gradient of the cut-off kernel is at most `D/|x|²`, uniformly in the radius. -/
theorem shortCutoff_gradient_bound {a : ℝ} {η : Phys → ℝ}
    (hη : GreenSmear a η) : ∃ D ≥ 0, ∀ {r : ℝ}, 0 < r → ∀ {x : Phys}, x ≠ 0 →
      ‖fderiv ℝ (shortCutoff η r) x‖ ≤ D/‖x‖^2 := by
  obtain ⟨C,hC,cut⟩ := chiR_gradient
  refine ⟨2*C+1,by positivity,?_⟩
  intro r hr x hx
  have pos := norm_pos_iff.mpr hx
  have g : ‖fderiv ℝ (shortKernel η) x‖ ≤ 1/‖x‖^2 := by
    simpa only [gradient,LinearIsometryEquiv.norm_map] using short_gradient_le hη hx
  by_cases hfar : 2*r < ‖x‖
  · rw [(shortCutoff_outside η hr hfar).fderiv_eq]
    exact g.trans (by gcongr; linarith)
  have hsize := shortKernel_bounds hη hx
  have root : C/r ≤ (2*C)/‖x‖ := by
    apply (div_le_div_iff₀ hr pos).mpr
    nlinarith [mul_le_mul_of_nonneg_left (le_of_not_gt hfar) hC]
  have t := (cut hr x).trans root
  have dc := (CoulombSystems.chiR_contDiff (R := r)).differentiable (by simp) x
  have dk := (short_smooth_off hη hx).differentiableAt (by simp)
  rw [show shortCutoff η r = (fun y => 1 - CoulombSystems.chiR r y) * shortKernel η from rfl,
    fderiv_mul (dc.const_sub 1) dk, fderiv_const_sub]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,norm_neg,Real.norm_of_nonneg (sub_nonneg.mpr (CoulombSystems.chiR_le_one _ _)),
    Real.norm_of_nonneg hsize.1]
  have hfirst := mul_le_mul (show 1-CoulombSystems.chiR r x ≤ 1 by linarith [CoulombSystems.chiR_nonneg r x])
    g (norm_nonneg _) zero_le_one
  have hlast := mul_le_mul hsize.2 t (norm_nonneg _) (inv_nonneg.mpr pos.le)
  change _ ≤ ‖x‖⁻¹ * _ at hlast
  apply (add_le_add hfirst hlast).trans_eq
  field_simp
  ring

end ThermalCrystals.ForceBalance
