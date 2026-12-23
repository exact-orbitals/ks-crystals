module

public import ThermalCrystals.Ground.AngularPoleTest

/-! # The mixed Coulomb source on the angular energy test -/

@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.ColumnRegularity
variable {H Q : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup Q] [NormedSpace ℂ Q] {n k : ℕ} {A : AngularEnergyFibre H Q n} {a δ : ℝ}
local notation "μ" => (volume : Measure Phys)
local notation "K" => Lp H 2 μ

omit [CompleteSpace H] in
/-- The norm of a L² representative, in the units of the real energy integrals. -/
theorem angular_toLp_norm {f : Phys → H} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖=Real.sqrt (∫ x, ‖f x‖^2) := by
  let z := hf.toLp f
  have h : ‖z‖^2=∫ x, ‖f x‖^2 := by
    rw [←@inner_self_eq_norm_sq ℂ _ _ _ _ z,L2.inner_def,←integral_re (L2.integrable_inner (𝕜:=ℂ) z z)]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [show z x=f x from hx,inner_self_eq_norm_sq]
  rw [←h,Real.sqrt_sq (norm_nonneg _)]

namespace AngularEnergySection

/-- The weighted energy section has the pointwise multiplier representative. -/
theorem weighted_section_apply (D : AngularEnergySection A k a δ) :
    D.weighted =ᵐ[μ] fun x => (angularWeight a δ ‖x‖*D.χ ‖x‖) • D.J (angularTail k D.u x) := by
  filter_upwards [D.J.coeFn_compLp (angularTail k D.u)] with x hx
  simp only [weighted,localizedTail,hx,Complex.coe_smul]

/-- Hardy gives A L² inverse-radius vector before applying a source bound. -/
theorem inv_weighted_mem [TopologicalSpace.SeparableSpace H] (D : AngularEnergySection A k a δ) :
    MemLp (fun x : Phys => ‖x‖⁻¹ • D.weighted x) 2 μ := by
  apply (memLp_two_iff_integrable_sq_norm (continuous_norm.measurable.inv.aestronglyMeasurable.smul D.weighted_mem.aestronglyMeasurable)).mpr
  have h := (localizedTail_hardy k D.u D.J _ D.weighted_mem D.dx_mem D.dx_weak).1
  change Integrable (fun x : Phys => ‖D.weighted x‖^2/‖x‖^2) μ at h
  change Integrable (fun x : Phys => ‖‖x‖⁻¹ • D.weighted x‖^2) μ
  simpa only [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,←div_eq_inv_mul,div_pow] using h

/-- A shorter conormal word enters the original Coulomb integral through its inverse-radius
energy alone. The two sections have the same cutoff and spectator cutoff. -/
theorem original_mixed_pole [TopologicalSpace.SeparableSpace H] (D P : AngularEnergySection A k a δ)
    (cut : P.χ=D.χ) (gate : P.J=D.J) (w : K)
    (hg : MemLp (fun x : Phys => angularWeight a δ ‖x‖*D.χ ‖x‖) ∞ μ)
    (test : ⇑w =ᵐ[μ] fun x => (angularWeight a δ ‖x‖*D.χ ‖x‖)^2 • D.J.adjoint (D.J (angularTail k D.u x))) (Z : ℝ) :
    let pole := fun x : Phys => ‖x‖⁻¹ • inner ℂ (w x) (P.u x)
    Integrable pole μ ∧ ‖(Z:ℂ)*(∫ x, pole x)‖ ≤ |Z| * Real.sqrt D.mass*Real.sqrt P.invEnergy := by
  intro pole
  let g := fun r => angularWeight a δ r*D.χ r
  let hD := fun x : Phys => ‖x‖⁻¹ • D.weighted x
  let hP := fun x : Phys => ‖x‖⁻¹ • P.weighted x
  have mD : MemLp hD 2 μ := D.inv_weighted_mem
  have mP : MemLp hP 2 μ := P.inv_weighted_mem
  let f := fun x : Phys => g ‖x‖ • D.J.adjoint (hD x)
  have mf : MemLp f 2 μ := hg.smul (D.J.adjoint.comp_memLp' mD)
  let p := mf.toLp f
  let z := D.weighted_mem.toLp D.weighted
  let t := mP.toLp hP
  have form : ⇑p =ᵐ[μ] fun x => (‖x‖⁻¹*(g ‖x‖)^2) • (D.J.adjoint.comp D.J) (angularTail k D.u x) := by
    filter_upwards [mf.coeFn_toLp,D.weighted_section_apply] with x hp hd
    rw [show p x=f x from hp]
    dsimp only [f,hD]
    rw [hd,D.J.adjoint.map_smul_of_tower,D.J.adjoint.map_smul_of_tower,smul_smul,smul_smul]
    congr 1;ring
  have fixed := angularTail_fixed_of_radial k D.u p (D.J.adjoint.comp D.J) (fun r => r⁻¹*(g r)^2) form
  have modal : inner ℂ p P.u=inner ℂ p (angularTail k P.u) :=
    (congrArg (fun v => inner ℂ v P.u) fixed.symm).trans (inner_angularTail_left k _ _)
  have left : pole =ᵐ[μ] fun x => inner ℂ (p x) (P.u x) := by
    filter_upwards [form,test] with x hx hw
    dsimp only [pole,ContinuousLinearMap.comp_apply] at *
    rw [hx,hw]
    simp only [←Complex.coe_smul,inner_smul_left,Complex.conj_ofReal,smul_eq_mul]
    simp only [Complex.ofReal_mul,g]
    ring
  have right : inner ℂ p (angularTail k P.u) = inner ℂ z t := by
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [form,D.weighted_mem.coeFn_toLp,mP.coeFn_toLp,D.weighted_section_apply,P.weighted_section_apply] with x hp hz ht hd hq
    rw [hp,show z x=D.weighted x from hz,show t x=hP x from ht,hd]
    dsimp only [hP,ContinuousLinearMap.comp_apply]
    rw [hq,cut,gate]
    simp only [←Complex.coe_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,D.J.adjoint_inner_left]
    simp only [g,Complex.ofReal_mul,Complex.ofReal_pow]
    ring
  have rep : (∫ x, pole x)=inner ℂ z t := (integral_congr_ae left).trans ((L2.inner_def p P.u).symm.trans (modal.trans right))
  refine ⟨(L2.integrable_inner (𝕜:=ℂ) p P.u).congr left.symm,?_⟩
  rw [rep,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg Z)
  have z_norm : ‖z‖=Real.sqrt D.mass := angular_toLp_norm D.weighted_mem
  have t_norm : ‖t‖=Real.sqrt P.invEnergy := by
    rw [show ‖t‖=Real.sqrt (∫ x, ‖hP x‖^2) from angular_toLp_norm mP]
    simp only [hP,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,←div_eq_inv_mul,div_pow,invEnergy]
  exact (norm_inner_le_norm _ _).trans_eq (congrArg₂ (·*·) z_norm t_norm)

end AngularEnergySection
end ThermalCrystals.Ground.ColumnRegularity
