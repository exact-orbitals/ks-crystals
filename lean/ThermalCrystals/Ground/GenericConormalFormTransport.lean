import ThermalCrystals.Ground.GenericConormalFlowDerivative
import ThermalCrystals.Ground.GenericAngularTaylorForm
import ThermalCrystals.Ground.GenericConormalLaplacian

/-! # Perturbation of the physical spectator form along each conormal flow -/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff
namespace ThermalCrystals.Ground.ColumnEngine

/-- Uniform scalar-pair derivatives on the chart give a genuine operator-norm
Lipschitz estimate on each contained segment. -/
theorem chartForm_norm_sub {X Q : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Q] [NormedSpace ℂ Q] (F : X → Q →L⋆[ℂ] Q →L[ℂ] ℂ)
    {U : Set X} (hU : Convex ℝ U) {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ x ∈ U, ∀ a b : Q, DifferentiableAt ℝ (fun y => F y a b) x)
    (hb : ∀ x ∈ U, ∀ a b : Q, ‖fderiv ℝ (fun y => F y a b) x‖ ≤ C*‖a‖*‖b‖)
    {y x : X} (hy : y ∈ U) (hx : x ∈ U) : ‖F y-F x‖ ≤ C*‖y-x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro a
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro b
  have h := hU.norm_image_sub_le_of_norm_fderiv_le (fun z hz => hd z hz a b) (fun z hz => hb z hz a b) hx hy
  change ‖F y a b-F x a b‖ ≤ C*‖y-x‖*‖a‖*‖b‖
  exact h.trans_eq (by ring)

theorem ConormalGenerator.flow_hasDerivAt (V : ConormalGenerator) (x : Phys) (t : ℝ) :
    HasDerivAt (fun s => V.flow s x) (V.generatorMap (V.flow t x)) t := by
  cases V with
  | dilation => simpa [ConormalGenerator.flow,ConormalGenerator.generatorMap] using
      (Real.hasDerivAt_exp t).smul_const x
  | rotation j => exact rotationFlow_hasDerivAt j x t

theorem ConormalGenerator.flow_norm_le (V : ConormalGenerator) (x : Phys) {t : ℝ} (ht : t ≤ 1) :
    ‖V.flow t x‖ ≤ Real.exp 1 * ‖x‖ := by
  cases V with
  | dilation =>
    simp only [ConormalGenerator.flow,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht) (norm_nonneg _)
  | rotation j =>
    change ‖rotationFlow j t x‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)) (norm_nonneg x)

/-- Finite displacement of the true rotation or dilation at unit-bounded time. -/
theorem ConormalGenerator.flow_displacement (V : ConormalGenerator) (x : Phys) {t : ℝ} (ht : |t| ≤ 1) :
    ‖V.flow t x-x‖ ≤ |t| *(‖V.generatorMap‖*Real.exp 1*‖x‖) := by
  have d (s : ℝ) (hs : s ∈ Icc (-1:ℝ) 1) : ‖deriv (fun s => V.flow s x) s‖ ≤ ‖V.generatorMap‖*Real.exp 1*‖x‖ := by
    rw [(V.flow_hasDerivAt x s).deriv,mul_assoc]
    exact (V.generatorMap.le_opNorm _).trans (mul_le_mul_of_nonneg_left (V.flow_norm_le x hs.2) (norm_nonneg _))
  have h := (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun s _ => (V.flow_hasDerivAt x s).differentiableAt) d (x := (0:ℝ)) (y := t)
  obtain ⟨hl,hr⟩ := abs_le.mp ht
  simpa [mul_comm |t|] using h (by constructor <;> norm_num) ⟨hl,hr⟩

/-- On an actual chart ball both the moved tag form and its subtraction at zero have
a uniform divided-difference bound. The factor of physical radius is retained. -/
theorem ConormalGenerator.chartForm_flow {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (V : ConormalGenerator) (F : Phys → Q →L⋆[ℂ] Q →L[ℂ] ℂ)
    {U : Set Phys} (hU : Convex ℝ U) {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ x ∈ U, ∀ a b : Q, DifferentiableAt ℝ (fun y => F y a b) x)
    (hb : ∀ x ∈ U, ∀ a b : Q, ‖fderiv ℝ (fun y => F y a b) x‖ ≤ C*‖a‖*‖b‖)
    (x : Phys) {t : ℝ} (ht : |t| ≤ 1) (hx : x ∈ U) (hm : V.flow t x ∈ U) :
    ‖F (V.flow t x)-F x‖ ≤ |t| *(C*‖V.generatorMap‖*Real.exp 1*‖x‖) := by
  apply (chartForm_norm_sub F hU hC hd hb hm hx).trans
  exact (mul_le_mul_of_nonneg_left (V.flow_displacement x ht) hC).trans_eq (by ring)


private theorem sqrt_integral_sq_lp {X Q : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] (u : Lp Q 2 μ) :
    Real.sqrt (∫ x, ‖u x‖^2 ∂μ) = ‖u‖ := by
  have h := lintegral_enorm_sq_eq (Lp.memLp u)
  rw [Lp.toLp_coeFn] at h
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => sq_nonneg _)
    ((Lp.stronglyMeasurable u).norm.pow _).aestronglyMeasurable]
  simp only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm,h]
  simp


end ThermalCrystals.Ground.ColumnEngine
