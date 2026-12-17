import ThermalCrystals.Ground.PhysicalLiftedCuspKinetic

/-! # Compact test functions for the lifted Coulomb conjugation -/

noncomputable section
open MeasureTheory Filter Set Metric ContinuousLinearMap
open scoped Topology InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnEngine
open private axis part part_smooth part_mul from ThermalCrystals.Ground.PhysicalLiftedCuspKinetic
open private smooth_multiplier_on_test gauge_partial from ThermalCrystals.Ground.GenericAngularCuspGauge

variable {n : ℕ}
private def multiplierRow (κ : ℝ) (i : Fin n) (x : Space n) := (κ*cuspDirection i x)*cuspGauge κ x

private theorem direction_diff (i : Fin n) {x : Space n} (hx : x≠0) :
    DifferentiableAt ℝ (cuspDirection i) x := by
  have h := (hasDerivAt_inv (norm_ne_zero_iff.mpr hx)).comp_hasFDerivAt x (cusp_norm_hasFDerivAt hx)
  change DifferentiableAt ℝ (fun y : Space n => y i / ‖y‖) x
  simp only [div_eq_mul_inv]
  exact ((EuclideanSpace.proj i : Space n →L[ℝ] ℝ).hasFDerivAt.mul h).differentiableAt

private theorem exp_smooth (κ : ℝ) {x : Space n} (hx : x≠0) : ContDiffAt ℝ ∞ (cuspGauge κ) x :=
  (contDiffAt_const.mul (contDiffAt_norm ℝ hx)).exp

private theorem second_row (κ : ℝ) (i : Fin n) {x : Space n} (hx : x≠0) :
    part i (multiplierRow κ i) x =
      (κ*cuspDirectionDerivative i i x + κ^2*(cuspDirection i x)^2)*cuspGauge κ x := by
  let a : Space n → ℝ := fun y => κ*cuspDirection i y
  have da : DifferentiableAt ℝ a x := (direction_diff i hx).const_mul κ
  have ds : DifferentiableAt ℝ (cuspGauge κ) x := (exp_smooth κ hx).differentiableAt (by simp)
  change fderiv ℝ (a*cuspGauge κ) x (axis i)=_
  rw [fderiv_mul da ds]
  have coordDer : fderiv ℝ a x (axis i)=κ*cuspDirectionDerivative i i x := by
    change fderiv ℝ ((fun _ : Space n => κ)*cuspDirection i) x (axis i)=_
    rw [fderiv_mul (differentiableAt_const _) (direction_diff i hx)]
    simp [axis,cuspDirection_partial i i hx]
  simp only [add_apply,smul_apply,smul_eq_mul]
  rw [coordDer]
  simp only [axis,gauge_partial κ hx i,a]
  ring

/-- On any test avoiding the pole one globally smooth function models the
gauge and its full trace on the entire test support. -/
theorem cusp_test_multiplier (κ : ℝ) {φ : Space n → ℝ} (away : (0 : Space n)∉tsupport φ) :
    ∃ s : Space n → ℝ, ContDiff ℝ ∞ s ∧ ∀ x∈tsupport φ,
      s x=cuspGauge κ x ∧ (∀ i, fderiv ℝ s x (EuclideanSpace.single i 1)=multiplierRow κ i x) ∧
      (∑ i, fderiv ℝ (fun y => fderiv ℝ s y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1))=
        (κ^2+κ*((n:ℝ)-1)/‖x‖)*cuspGauge κ x := by
  obtain ⟨s,ss,model⟩ := smooth_multiplier_on_test (cuspGauge κ) (fun _ h => exp_smooth κ h) away
  refine ⟨s,ss,fun x inside => ?_⟩
  have hx : x≠0 := fun h => away (h ▸ inside)
  have ev := model x inside
  have d (i : Fin n) : part i s =ᶠ[𝓝 x] multiplierRow κ i := by
    filter_upwards [eventually_eventually_nhds.mpr ev,isOpen_ne.mem_nhds hx] with y e y0
    have near : s =ᶠ[𝓝 y] cuspGauge κ := e
    exact (congrArg (fun B : Space n →L[ℝ] ℝ => B (axis i)) near.fderiv_eq).trans (gauge_partial κ y0 i)
  refine ⟨ev.eq_of_nhds,fun i => (d i).eq_of_nhds,?_⟩
  change ∑ i, part i (part i s) x = _
  have trace (i : Fin n) : part i (part i s) x =
      (κ*cuspDirectionDerivative i i x+κ^2*(cuspDirection i x)^2)*cuspGauge κ x :=
    (congrArg (fun B : Space n →L[ℝ] ℝ => B (axis i)) (d i).fderiv_eq).trans (second_row κ i hx)
  simp only [trace,←Finset.sum_mul,Finset.sum_add_distrib,←Finset.mul_sum,cuspDirection_sq_sum hx,cuspDirection_divergence hx]
  ring

end ThermalCrystals.Ground.LiftRegularity
