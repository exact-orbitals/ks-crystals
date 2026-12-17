import ThermalCrystals.Ground.GenericConormalGraphEquation

/-! # The transverse gauge terms in the original conormal chart form -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground.ColumnEngine
variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
local notation "μ" => (volume : Measure Phys)
local notation "W" => ProductChartGraph 3 Q H
local notation "Form" => Q →L⋆[ℂ] Q →L[ℂ] ℂ

omit [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q] in
/-- Adding the transverse constant form preserves every scalar jet estimate at a
fixed finite system. The added norm enters only the zeroth jet. -/
def ConormalChartForm.addConstant {U : Set Phys} (F : ConormalChartForm Q U) (ho : IsOpen U) (T : Form) : ConormalChartForm Q U where
  val x := F.val x + T
  smooth f h := (F.smooth f h).add contDiffOn_const
  bound m := by
    obtain ⟨C,hC,cap⟩ := F.bound m
    refine ⟨C+‖T‖,by positivity,fun j hj x hx f h => ?_⟩
    change ‖iteratedFDeriv ℝ j (fun y => F.val y f h + T f h) x‖ ≤ _
    have bound := cap j hj x hx f h
    have rest := ((T f).le_opNorm h).trans (mul_le_mul_of_nonneg_right (T.le_opNorm f) (norm_nonneg h))
    cases j with
    | zero =>
      simp only [norm_iteratedFDeriv_zero] at bound ⊢
      exact (norm_add_le _ _).trans ((add_le_add bound rest).trans_eq (by ring))
    | succ j =>
      change ‖iteratedFDeriv ℝ (j+1) ((fun y => F.val y f h)+(fun _ : Phys => T f h)) x‖ ≤ _
      rw [iteratedFDeriv_add_apply (((F.smooth f h).of_le (by simp)) x hx |>.contDiffAt (ho.mem_nhds hx)) contDiffAt_const,
        iteratedFDeriv_succ_const,Pi.zero_apply,add_zero]
      have plus : C≤C+‖T‖ := by
        have pos : 0≤‖T‖ := by positivity
        linarith
      exact bound.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right plus (norm_nonneg f)) (norm_nonneg h))

/-- The original transverse kinetic form, real radial drift and gauge shift on the
physical domain. Its coefficients are constant in the differentiated tag x. -/
def angularTransverseForm {n : ℕ} (E : Q →L[ℂ] H) (dy : Fin n → Q →L[ℂ] H) (dr : Q →L[ℂ] H) (ζ κ : ℝ) : Form :=
  (2:ℂ)⁻¹ • (∑ j, (innerSL ℂ).bilinearComp (dy j) (dy j)) + (ζ:ℂ) • (innerSL ℂ).bilinearComp E dr -
    (κ:ℂ) • (innerSL ℂ).bilinearComp E E

omit [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
private theorem integrated_transverse {n : ℕ} (E : Q →L[ℂ] H) (dy : Fin n → Q →L[ℂ] H) (dr : Q →L[ℂ] H) (ζ κ : ℝ)
    (v u : Lp Q 2 μ) :
    let a := fun x => angularTransverseForm E dy dr ζ κ (v x) (u x)
    Integrable a μ ∧ (∫ x : Phys, a x) = (2:ℂ)⁻¹*(∑ j, inner ℂ ((dy j).compLp v) ((dy j).compLp u))+
      (ζ:ℂ)*inner ℂ (E.compLp v) (dr.compLp u) -(κ:ℂ)*inner ℂ (E.compLp v) (E.compLp u) := by
  intro a
  let f := fun (B C : Q →L[ℂ] H) x => inner ℂ (B (v x)) (C (u x))
  have ae (B C : Q →L[ℂ] H) : f B C =ᵐ[μ] fun x => inner ℂ (B.compLp v x) (C.compLp u x) := by
    filter_upwards [B.coeFn_compLp v,C.coeFn_compLp u] with x hb hc
    rw [hb,hc]
  have good (B C : Q →L[ℂ] H) := (L2.integrable_inner (𝕜:=ℂ) (B.compLp v) (C.compLp u)).congr (ae B C).symm
  have read (B C : Q →L[ℂ] H) : (∫ x : Phys, f B C x)=inner ℂ (B.compLp v) (C.compLp u) := by
    rw [L2.inner_def];exact integral_congr_ae (ae B C)
  have shape : a=fun x => (2:ℂ)⁻¹*(∑ j, f (dy j) (dy j) x)+(ζ:ℂ)*f E dr x-(κ:ℂ)*f E E x := by
    funext x
    simp only [a,angularTransverseForm,sub_apply,add_apply,smul_apply,sum_apply,ContinuousLinearMap.bilinearComp_apply,smul_eq_mul]
    rfl
  have sumInt := integrable_finsetSum Finset.univ (fun j _ => good (dy j) (dy j))
  have addInt : Integrable (fun x => (2:ℂ)⁻¹*(∑ j, f (dy j) (dy j) x)+(ζ:ℂ)*f E dr x) μ := (sumInt.const_mul (2:ℂ)⁻¹).add ((good E dr).const_mul (ζ:ℂ))
  rw [shape]
  refine ⟨addInt.sub ((good E E).const_mul (κ:ℂ)),?_⟩
  rw [integral_sub addInt ((good E E).const_mul (κ:ℂ)),integral_add (sumInt.const_mul (2:ℂ)⁻¹) ((good E dr).const_mul (ζ:ℂ)),
    integral_const_mul,integral_const_mul,integral_const_mul,integral_finsetSum _ (fun j _ => good (dy j) (dy j))]
  simp only [read]

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
/-- Exact equality with the kinetic, pole, spectator, transverse drift and gauge
terms of the published GE action, at the identical supported graph test. -/
theorem angularPhysicalAction_total_form {U : Set Phys} (ho : IsOpen U) (A : ConormalChartForm Q U)
    {n : ℕ} (E : Q →L[ℂ] H) (dy : Fin n → Q →L[ℂ] H) (dr : Q →L[ℂ] H)
    (u : Lp Q 2 μ) (du : Fin 3 → Lp H 2 μ) (Z ζ κ : ℝ) (w : W) (inside : ∀ᵐ x ∂μ, x∉U → w.1 x=0) :
    angularPhysicalAction A.val E dy dr u du Z ζ κ w =
    (2:ℂ)⁻¹*(∑ j, inner ℂ (w.2 j) (du j))-(Z:ℂ)*(∫ x : Phys, ‖x‖⁻¹ • inner ℂ (E.compLp w.1 x) (E.compLp u x))+
      (∫ x : Phys, (A.addConstant ho (angularTransverseForm E dy dr ζ κ)).val x (w.1 x) (u x)) := by
  obtain ⟨C,_,cap⟩ := A.bound 0
  have fi := chartForm_pair_integrable_left A.val ho.measurableSet (fun f h => (A.smooth f h).continuousOn)
    (fun x hx f h => by simpa only [norm_iteratedFDeriv_zero] using cap 0 le_rfl x hx f h) w.1 u inside
  obtain ⟨ti,read⟩ := integrated_transverse E dy dr ζ κ w.1 u
  change _ = _-_ + ∫ x : Phys, A.val x (w.1 x) (u x) + angularTransverseForm E dy dr ζ κ (w.1 x) (u x)
  rw [integral_add fi ti,read]
  unfold angularPhysicalAction
  ring

end ThermalCrystals.Ground.ColumnEngine
