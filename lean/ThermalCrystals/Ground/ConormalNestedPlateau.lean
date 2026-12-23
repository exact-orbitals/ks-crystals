module

public import ThermalCrystals.Ground.ConormalNestedCharts

/-! # The inner transverse kinetic and drift test on a wider plateau -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground.ColumnRegularity
variable {F Q H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [TopologicalSpace.SeparableSpace F]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
variable {n : ℕ} {G : AngularChartDomain F Q H n}

omit [TopologicalSpace.SeparableSpace F] [TopologicalSpace.SeparableSpace Q] [TopologicalSpace.SeparableSpace H] in
omit [CompleteSpace F] [CompleteSpace Q] in
/-- For the squared inner mask, the three transverse kinetic pairings,
the gauged first derivative and the scalar shift all keep their values after
localization of the other entry by the wider mask. -/
theorem nested_transverse_form (S T : G.Mask) (vel : T.Velocity) (ζ κ : ℝ)
    (fixed : ∀ h, S.value (T.value h)=T.value h)
    (off : ∀ i h, T.value (S.derivative i h)=0) (f h : F) :
    angularTransverseForm G.kinetic G.dy vel.derivative ζ κ (T.full (T.full f)) (S.full h)=
    angularTransverseForm G.kinetic G.dy vel.derivative ζ κ (T.full (T.full f)) h := by
  have order : T.value.comp S.value = T.value := by
    have h : S.value.comp T.value=T.value := ContinuousLinearMap.ext fixed
    simpa only [ContinuousLinearMap.adjoint_comp,S.selfAdjoint,T.selfAdjoint] using congrArg ContinuousLinearMap.adjoint h
  have op (h : H) : T.value (S.value h)=T.value h := DFunLike.congr_fun order h
  have derivative (i : Fin n) : T.value (G.dy i (S.full h))=T.value (G.dy i h) := by
    rw [S.leibniz,map_add,op,off,add_zero]
  let g := T.full (T.full f)
  have inner_fixed (x y z : H) (eq : T.value y=T.value z) : ⟪T.value x,y⟫_ℂ=⟪T.value x,z⟫_ℂ := by
    rw [←T.selfAdjoint,ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_left,eq]
  have dy (i : Fin n) : ⟪G.dy i g,G.dy i (S.full h)⟫_ℂ=⟪G.dy i g,G.dy i h⟫_ℂ := by
    have read : G.dy i g=T.value (T.value (G.dy i f)+(2:ℝ) • T.derivative i (G.kinetic f)) := by
      change G.dy i ((T.full.comp T.full) f)=_
      rw [T.squared_derivative i f,T.selfAdjoint,map_add,T.value.map_smul_of_tower]
    rw [read]
    exact inner_fixed _ _ _ (derivative i)
  have kinetic : G.kinetic g=T.value (T.value (G.kinetic f)) := (T.kinetic _).trans (congrArg T.value (T.kinetic f))
  have mass : ⟪G.kinetic g,G.kinetic (S.full h)⟫_ℂ=⟪G.kinetic g,G.kinetic h⟫_ℂ := by
    rw [kinetic,S.kinetic]
    exact inner_fixed _ _ _ (op _)
  have drift : ⟪G.kinetic g,vel.derivative (S.full h)⟫_ℂ=⟪G.kinetic g,vel.derivative h⟫_ℂ := by
    rw [kinetic]
    apply inner_fixed
    change T.value (vel.row (fun i => G.dy i (S.full h)))=T.value (vel.row (fun i => G.dy i h))
    rw [←vel.commute,←vel.commute]
    exact congrArg vel.row (funext derivative)
  change angularTransverseForm G.kinetic G.dy vel.derivative ζ κ g (S.full h)=
    angularTransverseForm G.kinetic G.dy vel.derivative ζ κ g h
  simp only [angularTransverseForm,sub_apply,add_apply,smul_apply,sum_apply,ContinuousLinearMap.bilinearComp_apply,
    innerSL_apply_apply,dy,drift,mass]

omit [TopologicalSpace.SeparableSpace F] [TopologicalSpace.SeparableSpace Q] [TopologicalSpace.SeparableSpace H] in

omit [CompleteSpace F] [CompleteSpace Q] in
/-- The complete inner form plateau reduces to the original spectator form
plus the outer mask being constant on the inner support. -/
theorem ConormalInteriorStep.nested_of_spectator {s t : ConormalInteriorStep G}
    (scalar : ∀ x∈t.U, s.χ ‖x‖=1) (fixed : ∀ h, s.J.value (t.J.value h)=t.J.value h)
    (off : ∀ i h, t.J.value (s.J.derivative i h)=0)
    (form : ∀ x∈t.U, ∀ f h, t.F₀.val x (t.J.full (t.J.full f)) (s.J.full h)=t.F₀.val x (t.J.full (t.J.full f)) h) :
    s.Nested t := by
  refine ⟨scalar,fixed,fun x hx f h => ?_⟩
  exact congrArg₂ (·+·) (form x hx f h) (nested_transverse_form s.J t.J t.vel t.ζ t.κ fixed off f h)

end ThermalCrystals.Ground.ColumnRegularity
