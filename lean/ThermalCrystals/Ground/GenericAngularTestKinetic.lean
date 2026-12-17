import ThermalCrystals.Ground.GenericAngularChartTest
import ThermalCrystals.Ground.GenericAngularDirichlet
import ThermalCrystals.Ground.GenericAngularIMS

/-! # The original Dirichlet pairing with the squared angular test -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.ColumnEngine
open private chartWeak_map from ThermalCrystals.Ground.GenericProductChartMultiplier
variable {H Q : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
local notation "V" => Lp H 2 (volume : Measure Phys)

/-- A radial scalar and a bounded spectator map preserve the fixed high-tail space. -/
theorem angularTail_fixed_of_radial (k : ℕ) (u w : V) (M : H →L[ℂ] H) (χ : ℝ → ℝ)
    (eq : ⇑w =ᵐ[volume] fun x => χ ‖x‖ • M (angularTail k u x)) : angularTail k w=w := by
  have iden : ⇑w =ᵐ[volume] localizedTail k u M χ := by
    filter_upwards [eq,M.coeFn_compLp (angularTail k u)] with x hx hp
    simpa only [localizedTail,hp,Complex.coe_smul] using hx
  have h := (Lp.memLp w).ae_eq iden
  have wc : h.toLp _ = w := Lp.ext (h.coeFn_toLp.trans iden.symm)
  have low := localizedTail_orthogonal k u M χ h
  rw [wc] at low
  simp only [angularTail,sub_apply,one_apply_eq_self,sum_apply]
  have zero : (∑ i ∈ Finset.range k, angularProj i w) = 0 :=
    Finset.sum_eq_zero fun i hi => low i (Finset.mem_range.mp hi)
  rw [zero,sub_zero]

omit [CompleteSpace H] in
private theorem real_lp_pair (w v : V) : (inner ℂ w v).re =
    ∫ x : Phys, (inner ℂ (w x) (v x)).re := by
  rw [L2.inner_def]
  exact (integral_re (L2.integrable_inner (𝕜:=ℂ) w v)).symm

/-- Native x-kinetic IMS for the squared high-tail test in the compact product chart
core. The left pairing differentiates the original column in its second argument.
The lost term contains only the derivative of the actual radial scalar cutoff. -/
theorem angularChart_kinetic_test [TopologicalSpace.SeparableSpace H]
    (E : Q →L[ℂ] H) (J : H →L[ℂ] H) (B : Q →L[ℂ] Q)
    (preserves : ∀ f, E (B f)=J.adjoint (J (E f))) {U : Set Phys} (openU : IsOpen U)
    {D : Q → Prop} (dense : Dense {v | D v}) (k : ℕ) (χ : ℝ → ℝ)
    (smooth : ContDiff ℝ ∞ (fun x : Phys => χ ‖x‖)) (compact : HasCompactSupport (fun x : Phys => χ ‖x‖))
    (inside : tsupport (fun x : Phys => χ ‖x‖) ⊆ U) (u : Lp Q 2 (volume : Measure Phys)) (du : Fin 3 → V)
    (weak : HasHilbertWeakGradient (E.compLp u) (fun j => du j)) :
    let f := E.compLp u
    let v := angularTail k f
    let g := fun x : Phys => χ ‖x‖
    let dg := fun j x => fderiv ℝ g x (EuclideanSpace.single j 1)
    ∃ dv : Fin 3 → V, HasHilbertWeakGradient v (fun j => dv j) ∧
      ∃ w : ProductChartGraph 3 Q H, w ∈ productChartCore E U D ∧
      (⇑w.1 =ᵐ[volume] fun x => (g x)^2 • B (angularTail k u x)) ∧
      (⇑(E.compLp w.1) =ᵐ[volume] fun x => (g x)^2 • J.adjoint (J (v x))) ∧
      HasHilbertWeakGradient (E.compLp w.1) (fun j => w.2 j) ∧
      (∀ j, MemLp (fun x => dg j x • J (v x) + g x • J (dv j x)) 2 (volume : Measure Phys)) ∧
      HasHilbertWeakGradient (fun x => g x • J (v x)) (fun j x => dg j x • J (v x) + g x • J (dv j x)) ∧
      (∑ j, (inner ℂ (w.2 j) (du j)).re) =
        (∑ j, ∫ x : Phys, ‖dg j x • J (v x) + g x • J (dv j x)‖^2) -
        ∑ j, ∫ x : Phys, ‖dg j x • J (v x)‖^2 := by
  intro f v g dg
  obtain ⟨dv,wd,_⟩ := angularTail_H1_contraction k f du weak
  let T := J.adjoint.comp J
  have coe : ⇑v =ᵐ[volume] fun x => E (angularTail k u x) := by
    change ⇑(angularTail k (E.compLp u)) =ᵐ[volume] _
    rw [angularTail_compLp_between]
    exact E.coeFn_compLp _
  have wd' : HasHilbertWeakGradientN (fun x => E (angularTail k u x)) (fun j x => dv j x) :=
    chartWeakGradient_congr_ae wd coe (fun _ => .rfl)
  let p : ProductChartGraph 3 Q H := (angularTail k u,dv)
  obtain ⟨w,mem,val,grad,ww⟩ := productChart_squared_test E B T preserves openU dense smooth compact inside p wd'
  have val' : ⇑(E.compLp w.1) =ᵐ[volume] fun x => (g x)^2 • T (v x) := by
    filter_upwards [E.coeFn_compLp w.1,val,coe] with x hw hx v0
    rw [hw,hx,E.map_smul_of_tower,preserves,v0];rfl
  have weakW : HasHilbertWeakGradient (E.compLp w.1) (fun j x => w.2 j x) :=
    chartWeakGradient_congr_ae ww (Filter.EventuallyEq.symm (E.coeFn_compLp w.1)) (fun _ => .rfl)
  have eqW := angularTail_fixed_of_radial k f (E.compLp w.1) T (fun r => (χ r)^2) val'
  have wh : HasHilbertWeakGradient (angularTail k (E.compLp w.1)) (fun j x => w.2 j x) := by rw [eqW]; exact weakW
  have original := angularTail_dirichlet k (E.compLp w.1) f w.2 du w.2 dv weakW weak wh wd
  have mg := smooth.continuous.memLp_top_of_hasCompactSupport compact volume
  have mdg (j : Fin 3) : MemLp (dg j) ∞ (volume : Measure Phys) :=
    ((smooth.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_top_of_hasCompactSupport
      (compact.fderiv_apply ℝ _) volume
  have mv := J.comp_memLp v
  have mdv (j : Fin 3) := J.comp_memLp (dv j)
  have wv := chartWeak_map J (Lp.memLp v) (fun j => Lp.memLp (dv j)) wd
  have weight := wv.smooth_smul (mv.locallyIntegrable (by norm_num)) (fun j => (mdv j).locallyIntegrable (by norm_num)) smooth
  refine ⟨dv,wd,w,mem,val,val',weakW,fun j => ((mdg j).smul (r:=2) mv).add (mg.smul (mdv j)),weight,?_⟩
  have actual : (∑ j, (inner ℂ (w.2 j) (du j)).re) = ∑ j, (inner ℂ (w.2 j) (dv j)).re := by
    simpa only [Complex.re_sum] using congrArg Complex.re original
  rw [actual,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [real_lp_pair]
  apply Eq.trans _ (angular_localization_kinetic J v (dv j) g (dg j) (Lp.memLp v) (Lp.memLp _) mg (mdg j))
  apply integral_congr_ae
  filter_upwards [grad j,coe] with x hx he
  rw [hx,he]
  rfl

end ThermalCrystals.Ground.ColumnEngine
