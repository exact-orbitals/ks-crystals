import ThermalCrystals.Ground.GenericAngularTestKinetic
import ThermalCrystals.Ground.GenericAngularPhysicalFormPair

/-! # Exact high and low expansion of the original physical chart form -/

noncomputable section
open MeasureTheory Metric Set
open scoped InnerProductSpace ENNReal ContDiff
namespace ThermalCrystals.Ground.ColumnEngine

variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
local notation "μ" => (volume : Measure Phys)
local notation "V" => Lp Q 2 μ
local notation "Form" => Q →L⋆[ℂ] Q →L[ℂ] ℂ

/-- Integrability needs chart support in only the first argument. -/
theorem chartForm_pair_integrable_left [TopologicalSpace.SeparableSpace Q]
    (B : Phys → Form) {U : Set Phys} (mU : MeasurableSet U)
    (s : ∀ v z, ContinuousOn (fun x => B x v z) U) {K : ℝ}
    (cap : ∀ x ∈ U, ∀ v z, ‖B x v z‖ ≤ K*‖v‖*‖z‖)
    (w u : V) (off : ∀ᵐ x ∂μ, x∉U → w x=0) : Integrable (fun x => B x (w x) (u x)) μ := by
  classical
  have mem := (Lp.memLp u).indicator mU.nullMeasurableSet
  let z := mem.toLp _
  have here : ⇑z =ᵐ[μ] U.indicator (fun x => u x) := mem.coeFn_toLp
  have iz := chartForm_pair_integrable B mU s cap w z (here.mono fun x h hx => by simp only [h,indicator_of_notMem hx])
  apply iz.congr
  filter_upwards [here,off] with x hx hw
  by_cases h : x ∈ U
  · simp [hx,h]
  · simp [hw h]

private theorem constant_action (A : Form) (w u : V) :
    (∫ x, A (w x) (u x)) = inner ℂ w ((chartFormOperator A).compLp u) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(chartFormOperator A).coeFn_compLp u] with x hx
  rw [hx,chartFormOperator_pair]

/-- The original physical column splits into the true high tail and the finite collection of lower modes. -/
theorem ae_original_angular_split (k : ℕ) (u : V) :
    ∀ᵐ x ∂μ, u x = angularTail k u x + ∑ d : Fin k, angularProj d.val u x := by
  have all : u = angularTail k u + ∑ d : Fin k, angularProj d.val u := by
    simp only [angularTail,sub_apply,one_apply_eq_self,sum_apply]
    rw [←Fin.sum_univ_eq_sum_range (fun i => angularProj i u)]
    abel
  have sum := Lp.coeFn_fun_finsetSum Finset.univ (fun d : Fin k => angularProj d.val u)
  filter_upwards [Lp.coeFn_add (angularTail k u) (∑ d : Fin k, angularProj d.val u),sum] with x hx hs
  calc u x = (angularTail k u + ∑ d : Fin k, angularProj d.val u) x := congrArg (fun v : V => v x) all
       _ = _ := by rw [hx,Pi.add_apply,hs]

/-- Split the original form against a compact squared high test. The frozen form A₀
is independent of the tagged coordinate and drops from every off-diagonal term.
The second slot still contains the original unsplit state. -/
theorem angular_original_form_split [TopologicalSpace.SeparableSpace Q]
    (k : ℕ) (A₀ : Form) (B : Phys → Form) {U : Set Phys} (mU : MeasurableSet U)
    (s : ∀ v z, ContinuousOn (fun x => B x v z) U) {K : ℝ}
    (cap : ∀ x ∈ U, ∀ v z, ‖B x v z‖ ≤ K*‖v‖*‖z‖)
    (w u : V) (fixed : angularTail k w=w) (off : ∀ᵐ x ∂μ, x∉U → w x=0) :
    (∫ x, (A₀+B x) (w x) (u x)) = (∫ x, (A₀+B x) (w x) (angularTail k u x)) +
       ∑ d : Fin k, ∫ x, B x (w x) (angularProj d.val u x) := by
  have ci (v : V) : Integrable (fun x => A₀ (w x) (v x)) μ := by
    apply (L2.integrable_inner (𝕜:=ℂ) w ((chartFormOperator A₀).compLp v)).congr
    filter_upwards [(chartFormOperator A₀).coeFn_compLp v] with x hx
    rw [hx,chartFormOperator_pair]
  have bi (v : V) := chartForm_pair_integrable_left B mU s cap w v off
  have frozen : (∫ x, A₀ (w x) (u x)) = (∫ x, A₀ (w x) (angularTail k u x)) := by
    rw [constant_action,constant_action]
    calc _ = inner ℂ (angularTail k w) ((chartFormOperator A₀).compLp u) := by rw [fixed]
         _ = _ := by rw [inner_angularTail_left,angularTail_compLp_between]
  have term : (∫ x, B x (w x) (u x)) = (∫ x, B x (w x) (angularTail k u x)) +
      ∑ d : Fin k, ∫ x, B x (w x) (angularProj d.val u x) := by
    rw [←integral_finsetSum _ (fun d _ => bi (angularProj d.val u)),
      ←integral_add (bi (angularTail k u)) (integrable_finsetSum Finset.univ (fun (d : Fin k) _ => bi (angularProj d.val u)))]
    apply integral_congr_ae
    filter_upwards [ae_original_angular_split k u] with x h
    rw [h,map_add,map_sum]
  simp only [add_apply,integral_add (ci _) (bi _),frozen,term,add_assoc]

end ThermalCrystals.Ground.ColumnEngine
