import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! # Operator fields from physical form matrix elements on a closed ball -/

noncomputable section
open MeasureTheory Metric Set
open scoped InnerProductSpace ENNReal Topology
namespace ThermalCrystals.Ground.LiftRegularity

variable {F X : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The real Riesz representative of a bounded form; its scalar matrix element
is exactly the input form, with the order of its arguments preserved. -/
def matrixOperator (q : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) (C : ℝ) (h : ∀ v θ, ‖q v θ‖≤C*‖v‖*‖θ‖) : F →L[ℝ] F :=
  (InnerProductSpace.toDual ℝ F).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (q.mkContinuous₂ C h)

theorem matrixOperator_pair (q : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) (C : ℝ) (h : ∀ v θ, ‖q v θ‖≤C*‖v‖*‖θ‖) (v θ : F) :
    inner ℝ (matrixOperator q C h v) θ=q v θ :=
  InnerProductSpace.toDual_symm_apply

omit [CompleteSpace F] in
private theorem opNorm_of_pair (T : F →L[ℝ] F) {C : ℝ} (hC : 0≤C)
    (h : ∀ v θ, ‖inner ℝ (T v) θ‖≤C*‖v‖*‖θ‖) : ‖T‖≤C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro v
  have hb := h v (T v)
  rw [real_inner_self_eq_norm_sq,Real.norm_of_nonneg (sq_nonneg _),pow_two] at hb
  by_cases hv : ‖T v‖=0
  · rw [hv]; positivity
  exact le_of_mul_le_mul_right hb (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv))

theorem matrixOperator_norm (q : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) (C : ℝ) (hc : 0≤C)
    (h : ∀ v θ, ‖q v θ‖≤C*‖v‖*‖θ‖) : ‖matrixOperator q C h‖≤C :=
  opNorm_of_pair _ hc (fun v θ => (congrArg norm (matrixOperator_pair q C h v θ)).trans_le (h v θ))

/-- Radial projection onto the physical closed ball. -/
def chartClip (r : ℝ) (x : X) := (r/max r ‖x‖) • x

private theorem clip_cont {r : ℝ} (hr : 0<r) : Continuous (chartClip (X:=X) r) :=
  (continuous_const.div (continuous_const.max continuous_norm) (fun _ => (hr.trans_le (le_max_left ..)).ne')).smul continuous_id

theorem chartClip_mem {r : ℝ} (hr : 0<r) (x : X) : chartClip r x ∈ closedBall 0 r := by
  rw [mem_closedBall_zero_iff,chartClip,norm_smul,Real.norm_of_nonneg (div_nonneg hr.le (hr.le.trans (le_max_left ..)))]
  have p := hr.trans_le (le_max_left r ‖x‖)
  rw [div_mul_eq_mul_div,div_le_iff₀ p]
  exact mul_le_mul_of_nonneg_left (le_max_right ..) hr.le

theorem chartClip_eq {r : ℝ} (hr : 0<r) {x : X} (hx : x∈closedBall 0 r) : chartClip r x=x := by
  rw [chartClip,max_eq_left (mem_closedBall_zero_iff.mp hx),div_self hr.ne',one_smul]

/-- A uniform derivative bound for scalar matrix elements gives operator-norm
continuity. Radial projection extends the field to the whole y-space while
retaining every value on the physical closed ball. -/
theorem exists_chart_form_operator (q : X → F → F → ℝ) {r C L : ℝ} (hr : 0<r) (hc : 0≤C) (hl : 0≤L)
    (lin : ∀ y∈closedBall 0 r, ∃ Q : F →ₗ[ℝ] F →ₗ[ℝ] ℝ, ∀ v θ, Q v θ=q y v θ)
    (size : ∀ y∈closedBall 0 r, ∀ v θ, ‖q y v θ‖≤C*‖v‖*‖θ‖)
    (slope : ∀ v θ y, y∈closedBall 0 r → DifferentiableAt ℝ (fun t => q t v θ) y ∧
      ‖fderiv ℝ (fun t => q t v θ) y‖≤L*‖v‖*‖θ‖) :
    ∃ B : X → F →L[ℝ] F, Continuous B ∧ (∀ y, ‖B y‖≤C) ∧
      (∀ y v θ, inner ℝ (B y v) θ=q (chartClip r y) v θ) ∧
      ∀ y∈closedBall 0 r, ∀ v θ, inner ℝ (B y v) θ=q y v θ := by
  let U := closedBall (0:X) r
  let Q (y : U) := (lin y y.2).choose
  have repr (y : U) (v θ : F) : Q y v θ=q y v θ := (lin y y.2).choose_spec v θ
  have hQ (y : U) (v θ : F) : ‖Q y v θ‖≤C*‖v‖*‖θ‖ := (congrArg norm (repr y v θ)).trans_le (size _ y.2 v θ)
  let R (y : U) := matrixOperator (Q y) C (hQ y)
  have re (y : U) (v θ : F) : inner ℝ (R y v) θ=q y v θ := (matrixOperator_pair ..).trans (repr y v θ)
  have lip : LipschitzWith L.toNNReal R := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,Real.coe_toNNReal _ hl]
    rw [Subtype.dist_eq,dist_eq_norm]
    apply opNorm_of_pair _ (mul_nonneg hl (norm_nonneg _))
    intro v θ
    rw [sub_apply,inner_sub_left,re,re]
    have h := (convex_closedBall (0:X) r).norm_image_sub_le_of_norm_fderiv_le
      (fun t ht => (slope v θ t ht).1) (fun t ht => (slope v θ t ht).2) y.2 x.2
    exact h.trans_eq (by ring)
  let J (x : X) : U := ⟨chartClip r x,chartClip_mem hr _⟩
  have hj : Continuous J := (clip_cont hr).subtype_mk _
  refine ⟨fun x => R (J x),lip.continuous.comp hj,fun x => matrixOperator_norm _ C hc (hQ _),fun y v θ => re (J y) v θ,?_⟩
  intro y hy v θ
  exact (re (J y) v θ).trans (congrArg (fun t => q t v θ) (chartClip_eq hr hy))

end ThermalCrystals.Ground.LiftRegularity
