module

public import ThermalCrystals.Ground.AngularKineticSection
public import ThermalCrystals.Ground.AngularTransverseSection

/-! # The angular energy section from the original graph column -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ENNReal ContDiff
namespace ThermalCrystals.Ground.ColumnRegularity

/-- The full transverse energy domain F maps into the spectator form fibre Q and
then into the kinetic fibre H. Transverse derivatives are bounded on F; no norm
of a transverse derivative is included in the spectator coercivity assumption. -/
structure AngularChartDomain (F Q H : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup Q] [NormedSpace ℂ Q] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (n : ℕ) where
  spectator : F →L[ℂ] Q
  embed : Q →L[ℂ] H
  spec_inj : Function.Injective spectator
  embed_inj : Function.Injective embed
  dy : Fin n → F →L[ℂ] H

namespace AngularChartDomain
variable {F Q H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}
local notation "μ" => (volume : Measure Phys)

/-- The composite map from the form fibre to the Hilbert column. -/
def kinetic (G : AngularChartDomain F Q H n) := G.embed.comp G.spectator

/-- The angular energy fibre associated with the chart domain. -/
def fibre (G : AngularChartDomain F Q H n) : AngularEnergyFibre H Q n where
  embed := G.embed
  derivativeGraph i := (G.kinetic.prod (G.dy i)).range

omit [CompleteSpace F] [CompleteSpace Q] [CompleteSpace H] in
theorem derivative_singleValued (G : AngularChartDomain F Q H n) (i : Fin n) (h : H) :
    (0,h)∈G.fibre.derivativeGraph i → h=0 := by
  rintro ⟨f,e⟩
  have value := congrArg Prod.fst e
  change G.embed (G.spectator f) = 0 at value
  have h0 : f=0 := G.spec_inj (G.embed_inj (by simpa only [map_zero] using value))
  have d := congrArg Prod.snd e
  change G.dy i f=h at d
  simpa [h0] using d.symm

/-- The three actions are the same real mask on the full energy domain, the
spectator form space and the Hilbert fibre. Its transverse derivatives are the
ordinary commuting multipliers of the local y cutoff. -/
structure Mask (G : AngularChartDomain F Q H n) where
  full : F →L[ℂ] F
  form : Q →L[ℂ] Q
  value : H →L[ℂ] H
  derivative : Fin n → H →L[ℂ] H
  spec : ∀ f, G.spectator (full f)=form (G.spectator f)
  same : ∀ q, G.embed (form q)=value (G.embed q)
  selfAdjoint : value.adjoint=value
  leibniz : ∀ i f, G.dy i (full f)=value (G.dy i f)+derivative i (G.kinetic f)
  commute : ∀ i h, derivative i (value h)=value (derivative i h)

namespace Mask
variable {G : AngularChartDomain F Q H n} (J : G.Mask)
omit [CompleteSpace F] [CompleteSpace Q] in
theorem kinetic (f : F) : G.kinetic (J.full f)=J.value (G.kinetic f) := by
  change G.embed (G.spectator (J.full f))=_
  rw [J.spec,J.same];rfl

omit [CompleteSpace F] [CompleteSpace Q] in
theorem squared_kinetic (f : F) : G.kinetic ((J.full.comp J.full) f)=J.value.adjoint (J.value (G.kinetic f)) := by
  simp only [ContinuousLinearMap.comp_apply,J.kinetic,J.selfAdjoint]

omit [CompleteSpace F] [CompleteSpace Q] in
theorem squared_derivative (i : Fin n) (f : F) :
    G.dy i ((J.full.comp J.full) f)=J.value.adjoint (J.value (G.dy i f)) +
       (2:ℝ) • J.value.adjoint (J.derivative i (G.kinetic f)) := by
  simp only [ContinuousLinearMap.comp_apply,J.leibniz,J.kinetic,map_add,J.commute,J.selfAdjoint]
  rw [show (2:ℝ) = 1+1 by norm_num,add_smul,one_smul]
  abel

omit [CompleteSpace F] [CompleteSpace Q] in
theorem derivative_mem (i : Fin n) (f : F) :
    (J.value (G.kinetic f),J.value (G.dy i f)+J.derivative i (G.kinetic f))∈G.fibre.derivativeGraph i :=
  ⟨J.full f,Prod.ext (J.kinetic f) (J.leibniz i f)⟩

omit [CompleteSpace Q] in
/-- At any finite positive regularization all four energy integrals and the
original squared graph test are constructed from u in L²(F) and its ordinary
weak x-gradient. The full original graph may be used for the transverse and
spectator terms of that same test. -/
theorem exists_section [TopologicalSpace.SeparableSpace H] (k : ℕ) {a δ : ℝ} (hδ : 0<δ)
    (χ : ℝ → ℝ) {U : Set Phys} (openU : IsOpen U) {domain : F → Prop} (dense : Dense {f | domain f})
    (smooth : ContDiff ℝ ∞ (fun x : Phys => χ ‖x‖)) (compact : HasCompactSupport (fun x : Phys => χ ‖x‖))
    (inside : tsupport (fun x : Phys => χ ‖x‖) ⊆ U)
    (u : Lp F 2 μ) (du : Fin 3 → Lp H 2 μ)
    (weak : HasHilbertWeakGradient (G.kinetic.compLp u) (fun j => du j)) :
    let v := angularTail k u
    let g := fun r => angularWeight a δ r*χ r
    ∃ D : AngularEnergySection G.fibre k a δ, D.u=G.kinetic.compLp u ∧ D.J=J.value ∧ D.χ=χ ∧
      (D.formRep =ᵐ[μ] fun x => g ‖x‖ • J.form (G.spectator (v x))) ∧
      ∀ i, D.dy i =ᵐ[μ] fun x => g ‖x‖ • (J.value (G.dy i (v x))+J.derivative i (G.kinetic (v x))) := by
  intro v g
  let h := G.kinetic.compLp u
  let vh := angularTail k h
  have hv : ⇑vh =ᵐ[μ] fun x => G.kinetic (v x) := by
    change ⇑(angularTail k (G.kinetic.compLp u)) =ᵐ[μ] _
    rw [angularTail_compLp_between]
    exact G.kinetic.coeFn_compLp v
  have sg : ContDiff ℝ ∞ (fun x : Phys => g ‖x‖) := (contDiff_angularWeight a hδ).mul smooth
  have cg : HasCompactSupport (fun x : Phys => g ‖x‖) := compact.mul_left
  have ig : tsupport (fun x : Phys => g ‖x‖)⊆U := tsupport_mul_subset_right.trans inside
  have mg := sg.continuous.memLp_top_of_hasCompactSupport cg volume
  have mh := smooth.continuous.memLp_top_of_hasCompactSupport compact volume
  obtain ⟨dv,_,_,_,_,_,_,md,wd,_⟩ := angularChart_kinetic_test G.kinetic J.value (J.full.comp J.full)
    J.squared_kinetic openU dense k g sg cg ig u du weak
  have iden (r : ℝ → ℝ) : localizedTail k h J.value r =ᵐ[μ] fun x => r ‖x‖ • J.value (vh x) := by
    filter_upwards [J.value.coeFn_compLp vh] with x hx
    simp only [localizedTail,Complex.coe_smul,hx,vh]
  let dx := fun (i : Fin 3) (x : Phys) => fderiv ℝ (fun z : Phys => g ‖z‖) x (EuclideanSpace.single i 1) •
    J.value (vh x) + g ‖x‖ • J.value (dv i x)
  let Y := fun (i : Fin n) (x : Phys) => g ‖x‖ • (J.value (G.dy i (v x))+J.derivative i (G.kinetic (v x)))
  let f := fun x : Phys => g ‖x‖ • J.form (G.spectator (v x))
  let D : AngularEnergySection G.fibre k a δ := {
    u := h, J := J.value, χ := χ, dx := dx, dy := Y, formRep := f
    bare_mem := (mh.smul (r:=2) (J.value.comp_memLp vh)).ae_eq (iden χ).symm
    weighted_mem := (mg.smul (r:=2) (J.value.comp_memLp vh)).ae_eq (iden g).symm
    dx_mem := md
    dy_mem := fun i => mg.smul ((J.value.comp_memLp' ((G.dy i).comp_memLp v)).add ((J.derivative i).comp_memLp' (G.kinetic.comp_memLp v)))
    form_mem := mg.smul (J.form.comp_memLp' (G.spectator.comp_memLp v))
    dx_weak := chartWeakGradient_congr_ae wd (iden g).symm (fun _ => .rfl)
    dy_weak := by
      intro i
      filter_upwards [iden g,hv] with x hx he
      rw [hx,he]
      simpa only [Y,Prod.smul_mk,Complex.coe_smul] using
        (G.fibre.derivativeGraph i).smul_mem (g ‖x‖ : ℂ) (J.derivative_mem i (v x))
    form_coe := by
      filter_upwards [iden g,hv] with x hx he
      change G.embed (g ‖x‖ • J.form (G.spectator (v x))) = _
      rw [G.embed.map_smul_of_tower,J.same,hx,he];rfl }
  exact ⟨D,rfl,rfl,rfl,.rfl,fun _ => .rfl⟩

end Mask
end AngularChartDomain
end ThermalCrystals.Ground.ColumnRegularity
