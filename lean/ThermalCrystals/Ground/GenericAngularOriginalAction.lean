import ThermalCrystals.Ground.GenericAngularChartAction

/-! # Primitive energy action of the original physical angular equation -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal ContDiff
namespace ThermalCrystals.Ground.ColumnEngine

variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}
local notation "μ" => (volume : Measure Phys)
local notation "F" => Lp Q 2 μ
local notation "K" => Lp H 2 μ
local notation "W" => ProductChartGraph 3 Q H
local notation "Form" => Q →L⋆[ℂ] Q →L[ℂ] ℂ

/-- The native weak form at a joint graph test. Every term refers to the original
input. The scalar shift accommodates the zeroth-order term of the transverse gauge. -/
def angularPhysicalAction (A : Phys → Form) (E : Q →L[ℂ] H) (dy : Fin n → Q →L[ℂ] H)
    (dr : Q →L[ℂ] H) (u : F) (du : Fin 3 → K) (Z ζ κ : ℝ) (p : W) : ℂ :=
  (2:ℂ)⁻¹*(∑ j, inner ℂ (p.2 j) (du j)) +
  (2:ℂ)⁻¹*(∑ j, inner ℂ ((dy j).compLp p.1) ((dy j).compLp u)) +
  (∫ x, A x (p.1 x) (u x)) + ζ*inner ℂ (E.compLp p.1) (dr.compLp u) -
  Z*(∫ x : Phys, ‖x‖⁻¹ • inner ℂ (E.compLp p.1 x) (E.compLp u x)) -
  κ*inner ℂ (E.compLp p.1) (E.compLp u)

/-- Hardy gives the bare pole vector of a physical H¹ column and its action on any L² test. -/
theorem angular_original_pole_vector [TopologicalSpace.SeparableSpace H] (u : K) (du : Fin 3 → K)
    (weak : HasHilbertWeakGradient u (fun j => du j)) :
    ∃ p : K, (⇑p =ᵐ[μ] fun x => ‖x‖⁻¹ • u x) ∧ ∀ w : K, inner ℂ w p = ∫ x : Phys, ‖x‖⁻¹ • inner ℂ (w x) (u x) := by
  let f := fun x : Phys => ‖x‖⁻¹ • u x
  have m : MemLp f 2 μ := by
    have meas : AEStronglyMeasurable f μ := continuous_norm.measurable.inv.aestronglyMeasurable.smul (Lp.aestronglyMeasurable u)
    apply (memLp_two_iff_integrable_sq_norm meas).mpr
    have sq (x : Phys) : ‖f x‖^2 = ‖u x‖^2/‖x‖^2 := by simp only [f,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,←div_eq_inv_mul,div_pow]
    simp only [sq]
    exact (angular_hardy_integral 0 (Lp.memLp u) (fun j => Lp.memLp (du j)) weak (fun _ h => False.elim (by omega))).1
  refine ⟨m.toLp _,m.coeFn_toLp,fun w => ?_⟩
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [m.coeFn_toLp] with x hx
  change inner ℂ (w x) (m.toLp f x) = _
  rw [hx]
  simp only [f,←Complex.coe_smul,inner_smul_right,smul_eq_mul]

/-- The complete original physical action has a continuous realization on the entire
chart graph which agrees with its defining integrals on all chart-supported tests.
The singular pole vector is produced by three-dimensional Hardy from the given weak gradient. -/
theorem exists_angular_physical_action [TopologicalSpace.SeparableSpace H] [TopologicalSpace.SeparableSpace Q]
    (A : Phys → Form) {U : Set Phys} (mU : MeasurableSet U)
    (s : ∀ f h, ContinuousOn (fun x => A x f h) U) {C : ℝ} (hC : 0≤C)
    (cap : ∀ x∈U, ∀ f h, ‖A x f h‖≤C*‖f‖*‖h‖)
    (E : Q →L[ℂ] H) (dy : Fin n → Q →L[ℂ] H) (dr : Q →L[ℂ] H)
    (u : F) (du : Fin 3 → K) (weak : HasHilbertWeakGradient (E.compLp u) (fun j => du j))
    (Z ζ κ : ℝ) : ∃ L : W →L⋆[ℂ] ℂ, ∀ w : W, (∀ᵐ x ∂μ, x∉U → w.1 x=0) →
      L w=angularPhysicalAction A E dy dr u du Z ζ κ w := by
  obtain ⟨Aact,arel⟩ := exists_angular_chart_action A mU s hC cap u
  obtain ⟨p,_,pole⟩ := angular_original_pole_vector (E.compLp u) du weak
  let first : W →L[ℂ] F := ContinuousLinearMap.fst ℂ _ _
  let second : W →L[ℂ] (Fin 3 → K) := ContinuousLinearMap.snd ℂ _ _
  let obs (T : Q →L[ℂ] H) := (T.compLpL 2 μ).comp first
  let xpair (i : Fin 3) := (innerSLFlip ℂ (du i)).comp ((ContinuousLinearMap.proj i).comp second)
  let ypair (i : Fin n) := (innerSLFlip ℂ ((dy i).compLp u)).comp (obs (dy i))
  let pull (z : K) := (innerSLFlip ℂ z).comp (obs E)
  let L : W →L⋆[ℂ] ℂ := (2:ℂ)⁻¹ • (∑ i,xpair i) + (2:ℂ)⁻¹ • (∑ i,ypair i) + Aact.comp first +
    (ζ:ℂ) • pull (dr.compLp u) - (Z:ℂ) • pull p - (κ:ℂ) • pull (E.compLp u)
  refine ⟨L,fun w off => ?_⟩
  simp only [L,angularPhysicalAction,sub_apply,add_apply,smul_apply,sum_apply,smul_eq_mul,
    ContinuousLinearMap.comp_apply,xpair,ypair,pull,obs,first,second,ContinuousLinearMap.proj_apply,innerSLFlip_apply_apply]
  change _ - _*(inner ℂ _ p) - _ = _
  rw [pole,←arel (w.1) off]
  rfl

/-- The primitive equation on compact smooth scalar tensor spectator tests extends
to any chart-supported graph in the physical energy core. This statement takes
the original scalar integrals on each atom as its only equation premise. -/
theorem angularPhysicalAction_on_core [TopologicalSpace.SeparableSpace H] [TopologicalSpace.SeparableSpace Q]
    (A : Phys → Form) {U : Set Phys} (mU : MeasurableSet U)
    (s : ∀ f h, ContinuousOn (fun x => A x f h) U) {C : ℝ} (hC : 0≤C)
    (cap : ∀ x∈U, ∀ f h, ‖A x f h‖≤C*‖f‖*‖h‖)
    (E : Q →L[ℂ] H) (dy : Fin n → Q →L[ℂ] H) (dr : Q →L[ℂ] H)
    (u : F) (du : Fin 3 → K) (weak : HasHilbertWeakGradient (E.compLp u) (fun j => du j))
    (Z ζ κ : ℝ) (source : W →L⋆[ℂ] ℂ) (D : Q → Prop)
    (atom : ∀ (φ : Phys → ℂ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ), tsupport φ ⊆ U →
      ∀ f, D f → let b := productChartTensor E hs hc f
      angularPhysicalAction A E dy dr u du Z ζ κ b=source b)
    (w : W) (core : w ∈ productChartCore E U D) (inside : ∀ᵐ x ∂μ, x∉U → w.1 x=0) :
    angularPhysicalAction A E dy dr u du Z ζ κ w = source w := by
  obtain ⟨L,eq⟩ := exists_angular_physical_action A mU s hC cap E dy dr u du weak Z ζ κ
  have contain : productChartCore E U D ≤ (L-source).ker := by
    apply Submodule.topologicalClosure_minimal _ _ (L-source).isClosed_ker
    apply Submodule.span_le.mpr
    rintro z ⟨φ,hs,hc,hu,f,hf,v,d⟩
    let b := productChartTensor E hs hc f
    have defn : z=b := by
      have spec := productChartTensor_spec E hs hc f
      exact Prod.ext (Lp.ext (v.trans spec.1.symm)) (funext fun j => Lp.ext ((d j).trans (spec.2 j).symm))
    have off : ∀ᵐ x ∂μ, x∉U → z.1 x=0 := by
      filter_upwards [v] with x val out
      rw [val,image_eq_zero_of_notMem_tsupport (fun hx => out (hu hx)),zero_smul]
    change L z-source z=0
    rw [eq _ off,defn,atom φ hs hc hu f hf,sub_self]
  have zero := contain core
  change L w-source w=0 at zero
  rw [←eq w inside]
  exact sub_eq_zero.mp zero

end ThermalCrystals.Ground.ColumnEngine
