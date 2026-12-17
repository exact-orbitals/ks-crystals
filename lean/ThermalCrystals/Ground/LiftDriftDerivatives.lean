import Mathlib.Analysis.Normed.Module.Normalize
import ThermalCrystals.Ground.HilbertHardyFirst
import ThermalCrystals.Ground.LiftRegularityPuncture

/-! # Cartesian coefficients of the radial drift in lifted dimension -/

noncomputable section
open Set Metric MeasureTheory Filter NormedSpace
open scoped Topology ContDiff
namespace ThermalCrystals.Ground

private abbrev LiftE (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ}

/-- A Cartesian coefficient of the actual field κ X/|X|, taken as zero at zero. -/
def liftDriftComponent (κ : ℝ) (j : Fin n) (x : LiftE n) : ℝ := κ * (‖x‖⁻¹ * x j)

theorem liftDriftComponent_smooth (κ : ℝ) (j : Fin n) {x : LiftE n} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (liftDriftComponent κ j) x :=
  contDiffAt_const.mul (((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).mul
    (EuclideanSpace.proj j : LiftE n →L[ℝ] ℝ).contDiff.contDiffAt)

private theorem driftDerivative_smooth {c : LiftE n → ℝ} {x : LiftE n}
    (smooth : ContDiffAt ℝ ∞ c x) (w : List (Fin n)) : ContDiffAt ℝ ∞ (hardyCartesianDerivative c w) x := by
  induction w with
  | nil => exact smooth
  | cons j w ih => exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

/-- The classical Cartesian coefficient derivatives are smooth on the punctured lift. -/
theorem liftDriftComponent_derivative_smooth (κ : ℝ) (j : Fin n) (w : List (Fin n))
    {x : LiftE n} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (hardyCartesianDerivative (liftDriftComponent κ j) w) x :=
  driftDerivative_smooth (liftDriftComponent_smooth κ j hx) w

private theorem driftDerivative_scale {c : LiftE n → ℝ} (smooth : ∀ x ≠ 0, ContDiffAt ℝ ∞ c x)
    {r : ℝ} (positive : 0 < r) (invariant : ∀ x, c (r • x) = c x) (w : List (Fin n)) :
    ∀ x ≠ 0, hardyCartesianDerivative c w (r • x) = r⁻¹ ^ w.length * hardyCartesianDerivative c w x := by
  induction w with
  | nil => intro x _; simpa [hardyCartesianDerivative] using invariant x
  | cons j w ih =>
    intro x nonzero
    let D := hardyCartesianDerivative c w
    let S := r • ContinuousLinearMap.id ℝ (LiftE n)
    let v := EuclideanSpace.single j (1:ℝ)
    have hx : r • x ≠ 0 := smul_ne_zero positive.ne' nonzero
    have d1 := (driftDerivative_smooth (smooth (r • x) hx) w).differentiableAt (by simp)
    have d2 := (driftDerivative_smooth (smooth x nonzero) w).differentiableAt (by simp)
    have agree : (fun z => D (S z)) =ᶠ[𝓝 x] (fun z => r⁻¹^w.length * D z) := by
      filter_upwards [eventually_ne_nhds nonzero] with z hz
      exact ih z hz
    have first : HasFDerivAt (fun z => D (S z)) ((fderiv ℝ D (S x)).comp S) x :=
      d1.hasFDerivAt.comp x S.hasFDerivAt
    have second : HasFDerivAt (fun z => r⁻¹^w.length * D z) (r⁻¹^w.length • fderiv ℝ D x) x :=
      d2.hasFDerivAt.const_mul _
    have eq := congrArg (fun L : LiftE n →L[ℝ] ℝ => L v)
      (first.unique (second.congr_of_eventuallyEq agree))
    change fderiv ℝ D (r • x) v = r⁻¹^(w.length+1) * fderiv ℝ D x v
    change fderiv ℝ D (r • x) (r • v) = r⁻¹^w.length * fderiv ℝ D x v at eq
    rw [map_smul,smul_eq_mul] at eq
    rw [pow_succ]
    calc _ = r⁻¹ * (r * fderiv ℝ D (r • x) v) := by field_simp
         _ = _ := by rw [eq]; ring

/-- Each ordered derivative of the drift obeys its sharp radial power bound away from
zero. The constant comes only from the coefficient on the compact unit sphere. -/
theorem liftDriftComponent_derivative_bound (κ : ℝ) (j : Fin n) (w : List (Fin n)) :
    ∃ C ≥ (0:ℝ), ∀ x : LiftE n, x ≠ 0 →
      |hardyCartesianDerivative (liftDriftComponent κ j) w x| ≤ C * ‖x‖⁻¹ ^ w.length := by
  let c := liftDriftComponent κ j
  have continuous : ContinuousOn (fun x => |hardyCartesianDerivative c w x|) (sphere (0 : LiftE n) 1) := by
    intro x hx
    have hn : ‖x‖ = 1 := by simpa [mem_sphere] using hx
    have hx0 : x ≠ 0 := by intro h; simp [h] at hn
    exact (driftDerivative_smooth (liftDriftComponent_smooth κ j hx0) w).continuousAt.abs.continuousWithinAt
  obtain ⟨C,bound⟩ := (isCompact_sphere (0 : LiftE n) 1).bddAbove_image continuous
  refine ⟨max 0 C,le_max_left _ _,fun x hx => ?_⟩
  let r := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  have inv (z : LiftE n) : c (r • z) = c z := by
    simp [c,liftDriftComponent,norm_smul,Real.norm_of_nonneg hr.le,PiLp.smul_apply,smul_eq_mul,
      mul_inv_rev,hr.ne',mul_left_comm,mul_comm,mul_assoc]
  have hy : normalize x ≠ 0 := (normalize_eq_zero_iff x).not.mpr hx
  have hs : normalize x ∈ sphere (0 : LiftE n) 1 := by simpa [mem_sphere] using norm_normalize hx
  have scale := driftDerivative_scale (c := c) (fun z hz => liftDriftComponent_smooth κ j hz) hr inv w _ hy
  change hardyCartesianDerivative c w (‖x‖ • normalize x) = _ at scale
  rw [norm_smul_normalize] at scale
  rw [scale,abs_mul,abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hr.le) _),mul_comm]
  exact mul_le_mul_of_nonneg_right ((bound (Set.mem_image_of_mem _ hs)).trans (le_max_right _ _))
    (pow_nonneg (inv_nonneg.mpr hr.le) _)

end ThermalCrystals.Ground
