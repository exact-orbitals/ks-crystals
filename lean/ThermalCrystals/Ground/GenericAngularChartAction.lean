import ThermalCrystals.Ground.GenericAngularOriginalForm
import ThermalCrystals.Ground.GenericConormalFormTransport

/-! # The continuous primitive action of a bounded scalar-pair chart form -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ThermalCrystals.Ground.ColumnEngine

open private sqrt_integral_sq_lp from ThermalCrystals.Ground.GenericConormalFormTransport
variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
local notation "μ" => (volume : Measure Phys)
local notation "V" => Lp Q 2 μ
local notation "Form" => Q →L⋆[ℂ] Q →L[ℂ] ℂ

/-- At the original energy-domain input, the scalar-pair chart regularity constructs
a continuous antilinear form action on its L² test slot. It reads the full physical
integral on every test supported in the chart. -/
theorem exists_angular_chart_action [TopologicalSpace.SeparableSpace Q] (A : Phys → Form)
    {U : Set Phys} (mU : MeasurableSet U) (s : ∀ f h, ContinuousOn (fun x => A x f h) U)
    {C : ℝ} (hC : 0≤C) (cap : ∀ x∈U, ∀ f h, ‖A x f h‖ ≤ C*‖f‖*‖h‖)
    (u : V) : ∃ L : V →L⋆[ℂ] ℂ, ∀ v : V, (∀ᵐ x ∂μ, x∉U → v x=0) →
      L v = ∫ x, A x (v x) (u x) := by
  classical
  have mem := (Lp.memLp u).indicator mU.nullMeasurableSet
  let p := mem.toLp _
  have hp : ⇑p =ᵐ[μ] U.indicator (fun x => u x) := mem.coeFn_toLp
  have off : ∀ᵐ x ∂μ, x∉U → p x=0 := hp.mono fun x hx out => by simp [hx,out]
  let q := fun (v : V) (x : Phys) => A x (v x) (p x)
  have integ (v : V) : Integrable (q v) μ := chartForm_pair_integrable A mU s cap v p off
  let l : V →ₗ⋆[ℂ] ℂ := {
    toFun := fun v => ∫ x, q v x
    map_add' := fun v w => by
      rw [←integral_add (integ v) (integ w)]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_add v w] with x hx
      simp only [q,hx,Pi.add_apply,map_add,add_apply]
    map_smul' := fun t v => by
      change (∫ x, q (t • v) x) = (starRingEnd ℂ t) • ∫ x, q v x
      rw [←integral_smul]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul t v] with x hx
      simp [q,hx] }
  have bound (v : V) : ‖l v‖ ≤ (C*‖p‖)*‖v‖ := by
    have i := ((Lp.memLp v).norm.integrable_mul (Lp.memLp p).norm).const_mul C
    have b : ∀ᵐ x ∂μ, ‖q v x‖ ≤ C*(‖v x‖*‖p x‖) := by
      filter_upwards [off] with x hx
      by_cases inside : x∈U
      · exact (cap x inside _ _).trans_eq (mul_assoc ..)
      · simp [q,hx inside]
    have c := angular_integral_cauchy (Lp.memLp v).norm (Lp.memLp p).norm
      (.of_forall fun _ => norm_nonneg _) (.of_forall fun _ => norm_nonneg _)
    change (∫ x, ‖v x‖*‖p x‖) ≤ Real.sqrt (∫ x, ‖v x‖^2)*Real.sqrt (∫ x, ‖p x‖^2) at c
    rw [sqrt_integral_sq_lp,sqrt_integral_sq_lp] at c
    change ‖∫ x, q v x‖ ≤ _
    apply (norm_integral_le_of_norm_le i b).trans
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left c hC).trans_eq (by ring)
  refine ⟨l.mkContinuous _ bound,?_⟩
  intro v hv
  apply integral_congr_ae
  filter_upwards [hp,hv] with x hx hzero
  by_cases inside : x∈U
  · simp [q,hx,inside]
  · simp [q,hzero inside]

end ThermalCrystals.Ground.ColumnEngine
