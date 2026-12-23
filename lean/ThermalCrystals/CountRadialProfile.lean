module

public import ThermalCrystals.CountChartProfile
public import ThermalCrystals.CountCollarStatistic

/-! The boundary weight as a smooth function on `ℝ³` about the sphere of radius `R`. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped ContDiff
namespace ThermalCrystals.Interacting

/-- The boundary weight at the point `x`, for the sphere of radius `R` about `z`. -/
def radialCollar (z : Phys) (R r ℓ : ℝ) (x : Phys) := collarWeight r ℓ (‖x-z‖-R)

private theorem collarNearCenter (z : Phys) {R r ℓ : ℝ} (hr : 0<r) (hR : 2*r<R) :
    radialCollar z R r ℓ =ᶠ[𝓝 z] fun _ => 0 := by
  filter_upwards [ball_mem_nhds z (sub_pos.mpr hR)] with x hx
  have d : ‖x-z‖ < R-2*r := by simpa [mem_ball,dist_eq_norm] using hx
  exact collarWeight_zero hr _ _ (by rw [abs_of_neg (by linarith)]; linarith)

theorem radialCollar_smooth (z : Phys) {R r ℓ : ℝ} (hr : 0<r) (hR : 2*r<R) :
    ContDiff ℝ ∞ (radialCollar z R r ℓ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases eqn : x=z
  · subst x
    exact contDiffAt_const.congr_of_eventuallyEq (collarNearCenter z hr hR)
  · have norm : ContDiffAt ℝ ∞ (fun y : Phys => ‖y-z‖) x := (contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr eqn)
    exact (collarWeight_smooth r ℓ).contDiffAt.comp x (norm.sub contDiffAt_const)

theorem radialCollar_support (z : Phys) {R r ℓ : ℝ} (hr : 0<r) :
    tsupport (radialCollar z R r ℓ) ⊆ closedBall z (R+2*r) := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  by_contra out
  have h : R+2*r<‖x-z‖ := by simpa [mem_closedBall,dist_eq_norm] using out
  exact hx (collarWeight_zero hr _ _ (by rw [abs_of_pos (by linarith)]; linarith))

/-- The squared gradient is bounded by the weight: `ℓ² |∇w|² ≤ C w`, with `C` independent of the
sphere and of both scales. -/
theorem radialCollar_gradient_sq_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Phys) {R r ℓ : ℝ},
    0<ℓ → ℓ≤r → 2*r<R → ∀ x,
    (∑ j : Fin 3, (ℓ * fderiv ℝ (radialCollar z R r ℓ) x (EuclideanSpace.single j 1))^2)
      ≤ C*radialCollar z R r ℓ x := by
  obtain ⟨B,hB,cost⟩ := collarWeight_deriv_sq_le
  refine ⟨3*B,by positivity,?_⟩
  intro z R r ℓ hl scale hR x
  have hr := hl.trans_le scale
  have per (j : Fin 3) :
      (ℓ*fderiv ℝ (radialCollar z R r ℓ) x (EuclideanSpace.single j 1))^2 ≤ B*radialCollar z R r ℓ x := by
    by_cases eqn : x=z
    · subst x
      have eqn := (collarNearCenter (ℓ:=ℓ) z hr hR).fderiv_eq (𝕜:=ℝ)
      rw [eqn,(hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) z).fderiv]; simp only [zero_apply,mul_zero,zero_pow (by decide : 2≠0)]
      exact mul_nonneg hB (collarWeight_range _ _ _).1
    · let g := fun y : Phys => ‖y-z‖-R
      have dg : DifferentiableAt ℝ g x := ((differentiableAt_id.sub_const z).norm ℝ (sub_ne_zero.mpr eqn)).sub_const R
      let v : Phys := EuclideanSpace.single j 1
      have lip : LipschitzWith 1 g := by
        apply LipschitzWith.of_dist_le_mul
        intro u v
        simpa [g,Real.dist_eq,dist_eq_norm,one_mul] using (abs_norm_sub_norm_le (u-z) (v-z))
      have op : ‖fderiv ℝ g x‖ ≤ 1 := norm_fderiv_le_of_lipschitz ℝ lip
      have dir : |fderiv ℝ g x v| ≤ 1 := by
        have h := (fderiv ℝ g x).le_opNorm v
        simpa [Real.norm_eq_abs,v,PiLp.norm_single] using h.trans (mul_le_mul_of_nonneg_right op (norm_nonneg _))
      have chain : fderiv ℝ (radialCollar z R r ℓ) x v =
          deriv (collarWeight r ℓ) (g x) * fderiv ℝ g x v := by
        change fderiv ℝ ((collarWeight r ℓ) ∘ g) x v = _
        rw [fderiv_comp x ((collarWeight_smooth r ℓ).differentiable (by simp) _) dg,ContinuousLinearMap.comp_apply,fderiv_eq_deriv_mul]
      change (ℓ*fderiv ℝ (radialCollar z R r ℓ) x v)^2 ≤ B*collarWeight r ℓ (g x)
      rw [chain,←mul_assoc,mul_pow]
      have sqd : (fderiv ℝ g x v)^2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr dir
      exact (mul_le_mul_of_nonneg_left sqd (sq_nonneg _)).trans (by simpa using cost hl scale (g x))
  calc
    _ ≤ ∑ _j : Fin 3, B*radialCollar z R r ℓ x := Finset.sum_le_sum fun j _ => per j
    _ = _ := by simp; ring

end ThermalCrystals.Interacting
