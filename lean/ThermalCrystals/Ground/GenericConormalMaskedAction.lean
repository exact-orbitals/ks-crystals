import ThermalCrystals.Ground.GenericConormalQuotientSource
import ThermalCrystals.Ground.GenericConormalMaskedWord

/-! # The native scalar weak equation on a masked product chart graph -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground.ColumnEngine
local notation "μ" => (volume : Measure Phys)
variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
local notation "W" => ProductChartGraph 3 Q H

omit [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
private theorem form_tensor_value (A : Phys → Q →L⋆[ℂ] Q →L[ℂ] ℂ) (u w : Lp Q 2 μ)
    (φ : Phys → ℝ) (f : Q) (val : ⇑w =ᵐ[μ] fun x => φ x • f) :
    (∫ x : Phys, A x (w x) (u x)) = (∫ x : Phys, φ x • A x f (u x)) := by
  apply integral_congr_ae
  filter_upwards [val] with x hx
  simp [hx,←Complex.coe_smul]

omit [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
private theorem pole_tensor_value (E : Q →L[ℂ] H) (u w : Lp Q 2 μ)
    (φ : Phys → ℝ) (f : Q) (val : ⇑w =ᵐ[μ] fun x => φ x • f) :
    (∫ x : Phys, ‖x‖⁻¹ • ⟪E.compLp w x,E.compLp u x⟫_ℂ)=
    (∫ x : Phys, φ x • (‖x‖⁻¹ • ⟪E f,E (u x)⟫_ℂ)) := by
  apply integral_congr_ae
  filter_upwards [E.coeFn_compLp w,E.coeFn_compLp u,val] with x hw hu hx
  rw [hw,hu,hx,E.map_smul_of_tower]
  simp only [←Complex.coe_smul,inner_smul_left,Complex.conj_ofReal,smul_eq_mul,←mul_assoc]
  ring

/-- An original real scalar product law on a spectator subset gives the complete
angular action on its closed chart graph, including all Cartesian and spectator
kinetic, radial drift, bare-pole and shift terms. -/
theorem physicalAction_of_masked_row (E : Q →L[ℂ] H) {U O : Set Phys} (ho : IsOpen U)
    (openO : IsOpen O) (sub : O⊆U) (A : ConormalChartForm Q U)
    {n : ℕ} (dy : Fin n → Q →L[ℂ] H) (dr : Q →L[ℂ] H) (Z ζ κ : ℝ)
    (u : Lp Q 2 μ) (du : Fin 3 → Lp H 2 μ) (weak : HasHilbertWeakGradient (E.compLp u) (fun j => du j))
    (D : Q → Prop) (rhs : W →L⋆[ℂ] ℂ)
    (original : ∀ (φ : Phys → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ), tsupport φ⊆O →
      ∀ f, D f → tagFormRow E Z (A.addConstant ho (angularTransverseForm E dy dr ζ κ)).val u φ f=
        rhs (realChartTensor E hs hc f))
    (w : W) (mem : w∈productChartCore E O D) (off : ∀ᵐ x ∂μ, x∉O → w.1 x=0) :
    angularPhysicalAction A.val E dy dr u du Z ζ κ w=rhs w := by
  obtain ⟨B,hB,cap⟩ := A.bound 0
  obtain ⟨L,read⟩ := exists_angular_physical_action A.val openO.measurableSet
    (fun f h => (A.smooth f h).continuousOn.mono sub) hB (fun x hx f h => by
      simpa only [norm_iteratedFDeriv_zero] using cap 0 le_rfl x (sub hx) f h)
    E dy dr u du weak Z ζ κ
  rw [←read _ off]
  apply chart_action_eq_of_real_tensors E L rhs _ w mem
  intro φ hs hc inside f hf
  let p := realChartTensor E hs hc f
  have value := (realChartTensor_spec E hs hc f).1
  have poff : ∀ᵐ x ∂μ, x∉O → p.1 x=0 := by
    filter_upwards [value] with x hx out
    rw [show p.1 x=_ from hx,image_eq_zero_of_notMem_tsupport (fun h => out (inside h)),zero_smul]
  have wc := chartWeakGradient_congr_ae weak (E.coeFn_compLp u) (fun _ => .rfl)
  have pair := (conormalTagPair_realChart E Z u du wc hs hc f).1
  rw [read _ poff,angularPhysicalAction_total_form ho A E dy dr u du Z ζ κ p
    (poff.mono fun x hx out => hx (fun h => out (sub h))),←pair,←original φ hs hc inside f hf]
  apply congrArg₂ (·+·) rfl (form_tensor_value _ _ _ _ _ value)

end ThermalCrystals.Ground.ColumnEngine
