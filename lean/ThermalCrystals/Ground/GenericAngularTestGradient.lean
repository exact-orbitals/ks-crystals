import ThermalCrystals.Ground.GenericConormalFlowDomain
import ThermalCrystals.Ground.GenericAngularKineticSection

/-! # Every member of the physical chart core carries its true x-gradient -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground.ColumnEngine
open private probe_memLp inner_probe from ThermalCrystals.Ground.GenericConormalFlowDomain
open private integral_probe_sum from ThermalCrystals.Ground.PartialWaveGradientLinearity
variable {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "μ" => (volume : Measure Phys)
local notation "G" => ProductChartGraph 3 F H

omit [CompleteSpace H] in
private theorem tensor_gradient {ψ : Phys → ℂ} (s : ContDiff ℝ ∞ ψ) (h : H) :
    HasHilbertWeakGradient (fun x => ψ x • h) (fun j x => fderiv ℝ ψ x (EuclideanSpace.single j 1) • h) := by
  let f := fun x => ψ x • h
  have sf : ContDiff ℝ ∞ f := s.smul contDiff_const
  intro φ hs hc v
  let d := fun (T : Phys → H) x => fderiv ℝ T x v
  have sdf : Continuous (d f) := (sf.continuous_fderiv (by simp)).clm_apply continuous_const
  have sdφ : Continuous (fun x => fderiv ℝ φ x v) := (hs.continuous_fderiv (by simp)).clm_apply continuous_const
  have h1 : Integrable (fun x => fderiv ℝ φ x v • f x) μ := (sdφ.smul sf.continuous).integrable_of_hasCompactSupport ((hc.fderiv_apply ℝ v).smul_right)
  have h2 : Integrable (fun x => φ x • d f x) μ := (hs.continuous.smul sdf).integrable_of_hasCompactSupport hc.smul_right
  have h3 : Integrable (fun x => φ x • f x) μ := (hs.continuous.smul sf.continuous).integrable_of_hasCompactSupport hc.smul_right
  have ip := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (f:=φ) (g:=f) (v:=v)
    h1 h2 h3 (fun _ _ => hs.differentiable (by simp) _) (fun _ _ => sf.differentiable (by simp) _)
  have decomp : ∑ j : Fin 3, v j • EuclideanSpace.single j (1:ℝ)=v := by
    ext i; simp [Pi.single_apply,mul_ite,Finset.sum_ite_eq]
  have df (x : Phys) : fderiv ℝ f x v = ∑ j, v j • (fderiv ℝ ψ x (EuclideanSpace.single j 1) • h) := by
    change fderiv ℝ (fun y => ψ y • h) x v = _
    rw [fderiv_smul_const (s.differentiable (by simp) x) h,ContinuousLinearMap.smulRight_apply]
    conv_lhs => enter [1,2]; rw [←decomp]
    simp only [map_sum,map_smul,Finset.sum_smul,smul_assoc]
  change (∫ x, fderiv ℝ φ x v • f x) = _
  rw [←neg_neg (∫ x, fderiv ℝ φ x v • f x),←ip]
  simp only [df]

/-- The graph closure remembers the genuine distributional derivative. This reads
back the x-gradient of the exact witness selected by the energy inequality. -/
theorem productChartCore_weakGradient (E : F →L[ℂ] H) {U : Set Phys} {domain : F → Prop}
    {t : G} (ht : t∈productChartCore E U domain) :
    HasHilbertWeakGradient (E.compLp t.1) (fun j => t.2 j) := by
  intro φ hs hc v
  let d := fun x => fderiv ℝ φ x v
  have sd : Continuous d := (hs.continuous_fderiv (by simp)).clm_apply continuous_const
  have cd : HasCompactSupport d := hc.fderiv_apply ℝ v
  apply ext_inner_left ℂ
  intro h
  let probed := (probe_memLp sd cd h).toLp _
  let probe := (probe_memLp hs.continuous hc h).toLp _
  let P : G →L[ℂ] ℂ := ((innerSL ℂ probed).comp (E.compLpL 2 μ)).comp (ContinuousLinearMap.fst ℂ _ _) +
    ∑ j : Fin 3, (v j:ℂ) • (((innerSL ℂ probe).comp (ContinuousLinearMap.proj j)).comp (ContinuousLinearMap.snd ℂ _ _))
  have read (w : G) : P w = inner ℂ h (∫ x, d x • E.compLp w.1 x) + inner ℂ h (∫ x, φ x • ∑ j, v j • w.2 j x) := by
    rw [integral_probe_sum φ hs.continuous hc v w.2]
    simp only [P,add_apply,ContinuousLinearMap.comp_apply,
      sum_apply,smul_apply,ContinuousLinearMap.proj_apply,
      innerSL_apply_apply,inner_sum,smul_eq_mul]
    change ⟪(probe_memLp sd cd h).toLp _,E.compLp w.1⟫_ℂ + (∑ j, (v j:ℂ)*⟪(probe_memLp hs.continuous hc h).toLp _,w.2 j⟫_ℂ) = _
    apply congrArg₂ (·+·) (inner_probe (E.compLp w.1) sd cd h)
    apply Finset.sum_congr rfl
    intro j _
    rw [←Complex.coe_smul,inner_smul_right]
    exact congrArg ((v j:ℂ)*·) (inner_probe (w.2 j) hs.continuous hc h)
  have subset : productChartCore E U domain ≤ P.ker := by
    apply Submodule.topologicalClosure_minimal _ _ P.isClosed_ker
    apply Submodule.span_le.mpr
    rintro w ⟨ψ,s,c,_,f,_,val,grad⟩
    have eq : ⇑(E.compLp w.1) =ᵐ[μ] fun x => ψ x • E f := by
      filter_upwards [E.coeFn_compLp w.1,val] with x he hp
      rw [he,hp,map_smul]
    have weak : HasHilbertWeakGradient (E.compLp w.1) (fun j => w.2 j) :=
      chartWeakGradient_congr_ae (tensor_gradient s (E f)) eq.symm (fun j => (grad j).symm)
    change P w=0
    rw [read,show (∫ x, d x • E.compLp w.1 x)=-(∫ x, φ x • ∑ j, v j • w.2 j x) from weak φ hs hc v,inner_neg_right,neg_add_cancel]
  have eq : P t=0 := subset ht
  rw [read] at eq
  rw [inner_neg_right]
  exact eq_neg_of_add_eq_zero_left eq

end ThermalCrystals.Ground.ColumnEngine
