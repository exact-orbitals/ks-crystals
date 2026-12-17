import ThermalCrystals.Ground.GenericConormalMovedCoefficients

/-! # The same actual finite-volume column, graph and moved product law -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground.ColumnEngine.ConormalGenerator
open private test_change from ThermalCrystals.Ground.GenericConormalMovedColumn
open private sqrt_integral_sq_lp from ThermalCrystals.Ground.GenericConormalFormTransport
local notation "μ" => (volume : Measure Phys)

/-- Exact unweighted square-norm Jacobian for the actual L² representative. -/
theorem moved_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (V : ConormalGenerator) (t : ℝ)
    (u v : Lp H 2 μ) (move : ⇑v =ᵐ[μ] fun x => u (V.flow t x)) :
    ‖v‖^2=(V.scale t)⁻¹^3*‖u‖^2 := by
  have sq (z : Lp H 2 μ) : (∫ x : Phys, ‖z x‖^2)=‖z‖^2 := by
    have pos : 0 ≤ (∫ x : Phys, ‖z x‖^2 ∂μ) := integral_nonneg fun x => sq_nonneg _
    exact (Real.sq_sqrt pos).symm.trans (congrArg (fun a : ℝ => a^2) (sqrt_integral_sq_lp z))
  have val : (fun x : Phys => ‖v x‖^2) =ᵐ[μ] (fun x : Phys => ‖u (V.flow t x)‖^2) := move.mono fun x hx => congrArg (fun y : H => ‖y‖^2) hx
  have id := test_change (H:=ℝ) V t (fun _ => (1:ℝ)) (fun x : Phys => ‖u x‖^2)
  calc ‖v‖^2 = ∫ x : Phys, ‖v x‖^2 ∂μ := (sq v).symm
       _ = ∫ x : Phys, ‖u (V.flow t x)‖^2 ∂μ := integral_congr_ae val
       _ = (V.scale t)⁻¹^3*(∫ x : Phys, ‖u x‖^2 ∂μ) := by simpa only [one_smul,smul_eq_mul,one_mul] using id
       _ = _ := congrArg ((V.scale t)⁻¹^3 * ·) (sq u)

/-- The finite-time pullback has both the native H¹ graph and the pushed-forward
*original* product equation on its genuine transformed chart. No moved PDE,
difference quotient bound, or proposed derivative is an input. -/
theorem finite_flow_graph_equation {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (V : ConormalGenerator) (t : ℝ)
    (E : Q →L[ℂ] H) {U : Set Phys} (Z : ℝ) (F : Phys → Q →L⋆[ℂ] Q →L[ℂ] ℂ)
    (u : Lp Q 2 μ) (du : Fin 3 → Lp H 2 μ) (weak : HasHilbertWeakGradient (fun x => E (u x)) (fun j => du j))
    (S : (Phys → ℝ) → Q → ℂ) (base : TagFormEquation E U Z F u S) :
    ∃ v : Lp Q 2 μ, ∃ dv : Fin 3 → Lp H 2 μ, (⇑v =ᵐ[μ] fun x => u (V.flow t x)) ∧
      (∀ j, ⇑(dv j) =ᵐ[μ] V.flowGradient t (fun j => du j) j) ∧
      HasHilbertWeakGradient (fun x => E (v x)) (fun j => dv j) ∧ ‖v‖^2=(V.scale t)⁻¹^3*‖u‖^2 ∧
      TagFormEquation E (V.flow t ⁻¹' U) (V.scale t*Z)
        (fun x => (((V.scale t)^2 : ℝ) : ℂ) • F (V.flow t x)) v
        (fun φ a => (V.scale t)⁻¹ • S (φ ∘ V.flow (-t)) a) := by
  obtain ⟨v,dv,val,grad,hw⟩ := V.moved_column t E u du weak
  refine ⟨v,dv,val,grad,hw,V.moved_norm_sq t u v val,?_⟩
  have law := V.moved_form_equation t E Z F u S base
  intro φ hs hc inside a
  rw [←law _ hs hc inside a]
  apply congrArg₂ (·+·) <;> apply integral_congr_ae
  · filter_upwards [val] with x hx;rw [hx];rfl
  · filter_upwards [val] with x hx;rw [hx];rfl

end ThermalCrystals.Ground.ColumnEngine.ConormalGenerator
