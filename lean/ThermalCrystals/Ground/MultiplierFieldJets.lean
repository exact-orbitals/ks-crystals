module

public import ThermalCrystals.Ground.MultiplierFieldPatch
public import ThermalCrystals.Ground.MultiplierSelectedPair

/-! # First Cartesian jets of the two restored fields with the selected-pair force removed -/

@[expose] public noncomputable section
open Set Metric Filter
open scoped Topology ContDiff
namespace ThermalCrystals.Ground
open Interacting Spectator
namespace SpectatorSymbol

private theorem split_axis {A B : Phys → ℝ} {P V : Phys × Phys → ℝ} (x y : Phys)
    (eqn : ∀ z, V z = A z.1+B z.2+P z) (hV : DifferentiableAt ℝ V (x,y))
    {X Y : Phys →L[ℝ] ℝ} (hx : HasFDerivAt A X x) (hy : HasFDerivAt B Y y)
    (px : DifferentiableAt ℝ (fun u => P (u,y)) x) (py : DifferentiableAt ℝ (fun v => P (x,v)) y) (e : Phys) :
    iteratedFDeriv ℝ 1 V (x,y) (fun _ => (e,0)) = X e + fderiv ℝ (fun u => P (u,y)) x e ∧
    iteratedFDeriv ℝ 1 V (x,y) (fun _ => (0,e)) = Y e + fderiv ℝ (fun v => P (x,v)) y e := by
  have left : HasFDerivAt (fun u : Phys => (u,y)) ((ContinuousLinearMap.id ℝ Phys).prod 0) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
  have right : HasFDerivAt (fun v : Phys => (x,v)) ((0 : Phys →L[ℝ] Phys).prod (ContinuousLinearMap.id ℝ Phys)) y :=
    (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)
  have cx := (hV.hasFDerivAt : HasFDerivAt V _ ((fun u : Phys => (u,y)) x)).comp x left
  have cy := (hV.hasFDerivAt : HasFDerivAt V _ ((fun v : Phys => (x,v)) y)).comp y right
  have dx := (hx.add_const (B y)).add px.hasFDerivAt
  have dy := (hy.const_add (A x)).add py.hasFDerivAt
  have ax : (fun u => V (u,y)) = (fun u => (A u+B y)+P (u,y)) := funext fun u => eqn (u,y)
  have ay : (fun v => V (x,v)) = (fun v => (A x+B v)+P (x,v)) := funext fun v => eqn (x,v)
  change HasFDerivAt (fun u => V (u,y)) _ x at cx
  change HasFDerivAt (fun v => V (x,v)) _ y at cy
  rw [ax] at cx
  rw [ay] at cy
  constructor
  · simpa only [iteratedFDeriv_one_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply,zero_apply,add_apply] using
      congrArg (fun T : Phys →L[ℝ] ℝ => T e) (cx.unique dx)
  · simpa only [iteratedFDeriv_one_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply,zero_apply,add_apply] using
      congrArg (fun T : Phys →L[ℝ] ℝ => T e) (cy.unique dy)

/-- Both signed fields on the exterior equal the corresponding first jet of ground-state's
single multiplication increment minus the isolated selected-pair force. One chart,
one smear radius range and one bound work for both axes and every Cartesian component. -/
theorem first_jets {Λ : Lattice} (M : NeutralMotif Λ) {c R : Phys} (hne : c≠R) :
    ∃ δ₀ > (0:ℝ), ∀ δ, 0<δ → δ≤δ₀ → ∃ a>(0:ℝ), ∃ B ≥ (0:ℝ), ∃ L : ℕ, ∀ l (hl : 1≤l), L≤l →
    ∀ (Γ : GroundCell M l hl) {n : ℕ} (hn : M.q*l^3=n+2) (g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green)
      (η : NeutralSmear) {r : ℝ}, GreenSmear r η.profile → r≤a →
    let S := Λ.supercell l hl
    let X := greenProjection S c
    let Y := greenProjection S R
    ∀ (x y : Phys), ‖x‖<a → ‖y‖<a → ∀ e : Phys,
    let U := twoHoleSelectedPairIncrement g X Y
    (∀ q : twoHoleExteriorSet n X Y (δ/(l:ℝ)),
      let V := fun z : Phys × Phys => Γ.twoHolePotentialIncrement hn g X Y z q.val
      let Fx := restoredVector M l hl Γ.cell.green η c q.val x
      let Fy := restoredVector M l hl Γ.cell.green η R q.val y
      ((InnerProductSpace.toDual ℝ Phys) Fx e = iteratedFDeriv ℝ 1 V (x,y) (fun _ => (e,0))-fderiv ℝ (fun v => U v y) x e) ∧
      ((InnerProductSpace.toDual ℝ Phys) Fy e = iteratedFDeriv ℝ 1 V (x,y) (fun _ => (0,e))-fderiv ℝ (fun v => U x v) y e)) ∧
    ‖fderiv ℝ (fun v => U v y) x e‖ ≤ B*‖e‖ ∧ ‖fderiv ℝ (fun v => U x v) y e‖ ≤ B*‖e‖ := by
  obtain ⟨δ₀,hδ₀,model⟩ := exists_twoHole_compact_multiplier M hne
  obtain ⟨ap,hap,B,hB,Lp,pair⟩ := twoHoleSelectedPairIncrement_force Λ hne
  refine ⟨δ₀,hδ₀,?_⟩
  intro δ hδ small
  obtain ⟨am,ham,Lm,rep⟩ := model δ hδ small
  obtain ⟨af,haf,Lf,fields⟩ := exists_restored_derivatives M c R hδ
  let a := min am (min ap af)
  have ha : 0<a := lt_min ham (lt_min hap haf)
  have hm : a≤am := min_le_left ..
  have hp : a≤ap := (min_le_right ..).trans (min_le_left ..)
  have hf : a≤af := (min_le_right ..).trans (min_le_right ..)
  refine ⟨a,ha,B,hB,max Lm (max Lp Lf),?_⟩
  intro l hl large Γ n hn g η r hη hr S X Y x y hx hy e U
  have ld := (le_max_right Lm (max Lp Lf)).trans large
  have px := pair l ((le_max_left Lp Lf).trans ld) hl Γ.cell.green_eq g x y (hx.le.trans hp) (hy.le.trans hp)
  have bx := ((fderiv ℝ (fun v => U v y) x).le_opNorm e).trans (mul_le_mul_of_nonneg_right px.1.2 (norm_nonneg _))
  have by' := ((fderiv ℝ (fun v => U x v) y).le_opNorm e).trans (mul_le_mul_of_nonneg_right px.2.2 (norm_nonneg _))
  refine ⟨?_,bx,by'⟩
  intro q V Fx Fy
  have fd := fields l hl ((le_max_right Lp Lf).trans ld) Γ.cell.green_eq g η hη (hr.trans hf) hn q
  obtain ⟨F,sF,eF⟩ := rep l hl ((le_max_left ..).trans large) Γ hn g
  have inside : (x,y) ∈ ball (0:Phys × Phys) am := mem_ball_zero_iff.mpr (max_lt (hx.trans_le hm) (hy.trans_le hm))
  have dif : DifferentiableAt ℝ V (x,y) := by
    let ev : C(twoHoleExteriorSet n X Y (δ/(l:ℝ)),ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ q
    have d := ev.contDiff.contDiffAt.comp (x,y) (sF.contDiffAt (isOpen_ball.mem_nhds inside))
    have near : (ev ∘ F) =ᶠ[𝓝 (x,y)] V := by filter_upwards [isOpen_ball.mem_nhds inside] with z hz using eF z hz q
    exact (d.differentiableAt (by simp)).congr_of_eventuallyEq near.symm
  have h := split_axis x y (fun z => Γ.twoHolePotentialIncrement_split hn g X Y z q.val) dif
    (fd x (hx.trans_le hf)).1 (fd y (hy.trans_le hf)).2 px.1.1 px.2.1 e
  exact ⟨eq_sub_of_add_eq h.1.symm,eq_sub_of_add_eq h.2.symm⟩
end SpectatorSymbol
end ThermalCrystals.Ground
