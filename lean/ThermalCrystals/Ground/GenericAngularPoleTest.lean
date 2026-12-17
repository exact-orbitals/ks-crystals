import ThermalCrystals.Ground.GenericAngularTestKinetic
import ThermalCrystals.Ground.GenericAngularCoulombDrift

/-! # The Coulomb pole on the original squared angular test -/

noncomputable section
open MeasureTheory
open scoped ENNReal InnerProductSpace
namespace ThermalCrystals.Ground.ColumnEngine

variable {H Q : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup Q] [NormedSpace ℂ Q] {ny k : ℕ} {A : AngularEnergyFibre H Q ny} {a δ : ℝ}

omit [CompleteSpace H] in
private theorem real_smul_re (s : ℝ) (v w : H) : (inner ℂ (s • v) w).re = s*(inner ℂ v w).re := by
  rw [←Complex.coe_smul,inner_smul_left]; simp

omit [CompleteSpace H] in
private theorem realLpPair (v u : Lp H 2 (volume : Measure Phys)) : (inner ℂ v u).re =
    ∫ x, (inner ℂ (v x) (u x)).re := by
  rw [L2.inner_def]
  exact (integral_re (L2.integrable_inner (𝕜:=ℂ) v u)).symm

/-- The physical high-tail Hardy estimate makes the pole pairing integrable before
testing. Orthogonality removes the low modes of the original column even with the
singular radial Coulomb multiplier; this includes an interstitial pole Z=0. -/
theorem AngularEnergySection.original_pole_test [TopologicalSpace.SeparableSpace H]
    (D : AngularEnergySection A k a δ) (Z : ℝ) (hZ : 0≤Z)
    (w : Lp H 2 (volume : Measure Phys))
    (hg : MemLp (fun x : Phys => angularWeight a δ ‖x‖ * D.χ ‖x‖) ∞ (volume : Measure Phys))
    (test : ⇑w =ᵐ[volume] fun x => (angularWeight a δ ‖x‖ * D.χ ‖x‖)^2 • D.J.adjoint (D.J (angularTail k D.u x))) :
    let P := fun x : Phys => Z*(inner ℂ (w x) (D.u x)).re/‖x‖
    Integrable P volume ∧ (∫ x, P x) = ∫ x : Phys, Z*(‖D.weighted x‖^2/‖x‖) ∧
      (∫ x, P x) ≤ Z*Real.sqrt D.invEnergy*Real.sqrt D.mass := by
  intro P
  let g := fun r => angularWeight a δ r * D.χ r
  let v := angularTail k D.u
  let J := D.J
  have weighted : D.weighted =ᵐ[volume] fun x => g ‖x‖ • J (v x) := by
    filter_upwards [J.coeFn_compLp v] with x hx
    change (g ‖x‖ : ℂ) • J.compLp v x = _
    rw [hx,Complex.coe_smul]
  let h := fun x : Phys => ‖x‖⁻¹ • D.weighted x
  have mh : MemLp h 2 (volume : Measure Phys) := by
    have me : AEStronglyMeasurable h volume := continuous_norm.measurable.inv.aestronglyMeasurable.smul D.weighted_mem.aestronglyMeasurable
    apply (memLp_two_iff_integrable_sq_norm me).mpr
    have hi := (localizedTail_hardy k D.u D.J _ D.weighted_mem D.dx_mem D.dx_weak).1
    change Integrable (fun x : Phys => ‖D.weighted x‖^2/‖x‖^2) (volume : Measure Phys) at hi
    have same (x : Phys) : ‖h x‖^2 = ‖D.weighted x‖^2/‖x‖^2 := by
      simp only [h,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,←div_eq_inv_mul,div_pow]
    simp only [same]
    exact hi
  let t := fun x : Phys => g ‖x‖ • J.adjoint (h x)
  have mt : MemLp t 2 (volume : Measure Phys) := hg.smul (J.adjoint.comp_memLp' mh)
  let p := mt.toLp t
  have pt : ⇑p =ᵐ[volume] fun x => (‖x‖⁻¹*(g ‖x‖)^2) • (J.adjoint.comp J) (v x) := by
    filter_upwards [mt.coeFn_toLp,weighted] with x hx hw
    rw [show p x=t x from hx]
    dsimp only [t,h]
    rw [hw,J.adjoint.map_smul_of_tower,J.adjoint.map_smul_of_tower,smul_smul,smul_smul]
    congr 1;ring
  have ep := angularTail_fixed_of_radial k D.u p (J.adjoint.comp J) (fun r => r⁻¹*(g r)^2) pt
  have modal : inner ℂ p D.u = inner ℂ p v := by
    calc _ = inner ℂ (angularTail k p) D.u := by rw [ep]
         _ = _ := inner_angularTail_left k _ _
  have left : P =ᵐ[volume] fun x => Z*(inner ℂ (p x) (D.u x)).re := by
    filter_upwards [pt,test] with x hp hw
    dsimp only [P]
    rw [hp,hw,real_smul_re,real_smul_re]
    dsimp only [ContinuousLinearMap.comp_apply,J,g,v]
    ring
  have right : (fun x => Z*(inner ℂ (p x) (v x)).re) =ᵐ[volume] fun x => Z*(‖D.weighted x‖^2/‖x‖) := by
    filter_upwards [pt,weighted] with x hp hw
    rw [hp,hw,real_smul_re,ContinuousLinearMap.comp_apply,J.adjoint_inner_left,
      show (inner ℂ (J (v x)) (J (v x))).re=‖J (v x)‖^2 from @inner_self_eq_norm_sq ℂ H _ _ _ _]
    simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    ring
  have integ : Integrable P volume := ((L2.integrable_inner (𝕜:=ℂ) p D.u).re.const_mul Z).congr left.symm
  have pair := congrArg (fun z : ℂ => Z*z.re) modal
  change Z*(inner ℂ p D.u).re = Z*(inner ℂ p v).re at pair
  rw [realLpPair,realLpPair,←integral_const_mul,←integral_const_mul] at pair
  have e := (integral_congr_ae left).trans (pair.trans (integral_congr_ae right))
  exact ⟨integ,e,e.le.trans (D.pole_bound hZ)⟩

end ThermalCrystals.Ground.ColumnEngine
