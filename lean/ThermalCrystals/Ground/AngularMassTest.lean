module

public import ThermalCrystals.Ground.AngularPoleTest

/-! # The scalar shift on the original squared angular test -/

@[expose] public noncomputable section
open MeasureTheory
namespace ThermalCrystals.Ground.ColumnRegularity
variable {H Q : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup Q] [NormedSpace ℂ Q] {ny k : ℕ} {A : AngularEnergyFibre H Q ny} {a δ : ℝ}
/-- A constant scalar term in the weak equation acts on the mass of the
once-masked high tail, including the complete cutoff plateau. -/
theorem AngularEnergySection.original_mass_test (D : AngularEnergySection A k a δ)
    (w : Lp H 2 (volume : Measure Phys))
    (test : ⇑w =ᵐ[volume] fun x => (angularWeight a δ ‖x‖ * D.χ ‖x‖)^2 • D.J.adjoint (D.J (angularTail k D.u x))) :
    (inner ℂ w D.u).re=D.mass := by
  let g := fun r => angularWeight a δ r * D.χ r
  let v := angularTail k D.u
  have fixed := angularTail_fixed_of_radial k D.u w (D.J.adjoint.comp D.J) (fun r => (g r)^2) test
  have modal : inner ℂ w D.u=inner ℂ w v :=
    (congrArg (fun p => inner ℂ p D.u) fixed.symm).trans (inner_angularTail_left k _ _)
  rw [modal,L2.inner_def]
  apply (integral_re (L2.integrable_inner (𝕜:=ℂ) w v)).symm.trans
  apply integral_congr_ae
  filter_upwards [test,D.J.coeFn_compLp v] with x hw hJ
  change w x=(g ‖x‖)^2 • D.J.adjoint (D.J (v x)) at hw
  change (inner ℂ (w x) (v x)).re=‖(g ‖x‖ : ℂ) • D.J.compLp v x‖^2
  rw [hw,hJ,←Complex.coe_smul,inner_smul_left,D.J.adjoint_inner_left]
  simp only [Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,Complex.coe_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  exact congrArg ((g ‖x‖)^2*·) (@inner_self_eq_norm_sq ℂ H _ _ _ (D.J (v x)))

end ThermalCrystals.Ground.ColumnRegularity
