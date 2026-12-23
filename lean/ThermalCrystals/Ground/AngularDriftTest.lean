module

public import ThermalCrystals.Ground.AngularTransverseTest
public import ThermalCrystals.Ground.AngularCoulombDrift

/-! # The original transverse Coulomb drift on the squared angular test -/

@[expose] public noncomputable section
open MeasureTheory
open scoped ENNReal
namespace ThermalCrystals.Ground.ColumnRegularity
variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "X" => (volume : Measure Phys)

/-- The signed drift tests the original transverse derivative. Its high part is the
difference between the derivative of the localized column and its cutoff
derivative. The operator d can be the radial transverse derivative of the energy graph. -/
theorem angularChart_drift_test (k : ℕ) (u : Lp F 2 X) (w : Lp H 2 X) (g : ℝ → ℝ)
    (hg : MemLp (fun x : Phys => g ‖x‖) ∞ X) (E d : F →L[ℂ] H) (J J' : H →L[ℂ] H)
    (test : ⇑w =ᵐ[X] fun x => (g ‖x‖)^2 • J.adjoint (J (angularTail k (E.compLp u) x)))
    {ζ : ℝ} (hζ : 0 ≤ ζ) :
    let v := angularTail k u
    let m := fun x : Phys => g ‖x‖ • J (E (v x))
    let y := fun x : Phys => g ‖x‖ • (J (d (v x))+J' (E (v x)))
    let c := fun x : Phys => g ‖x‖ • J' (E (v x))
    0-(ζ*(inner ℂ w (d.compLp u)).re) ≤
      ζ*Real.sqrt (∫ x, ‖y x‖^2)*Real.sqrt (∫ x, ‖m x‖^2) +
      (∫ x, ‖c x‖^2)/2 + ζ^2/2*(∫ x, ‖m x‖^2) := by
  intro v m y c
  have hf := angularTail_fixed_of_radial k (E.compLp u) w (J.adjoint.comp J) (fun r => (g r)^2) test
  have modal : inner ℂ w (d.compLp u) = inner ℂ w (d.compLp v) := by
    calc _ = inner ℂ (angularTail k w) (d.compLp u) := by rw [hf]
         _ = _ := by rw [inner_angularTail_left,angularTail_compLp_between]
  have m1 := J.comp_memLp' (d.comp_memLp v)
  have m2 := J'.comp_memLp' (E.comp_memLp v)
  have mm : MemLp m 2 X := hg.smul (J.comp_memLp' (E.comp_memLp v))
  have my : MemLp y 2 X := hg.smul (m1.add m2)
  have mc : MemLp c 2 X := hg.smul m2
  have trace : (inner ℂ w (d.compLp u)).re = ∫ x, (inner ℂ (m x) (y x-c x)).re := by
    rw [modal,L2.inner_def]
    apply (integral_re (L2.integrable_inner (𝕜:=ℂ) w (d.compLp v))).symm.trans
    apply integral_congr_ae
    rw [angularTail_compLp_between] at test
    filter_upwards [test,E.coeFn_compLp v,d.coeFn_compLp v] with x hw he hd
    change w x=(g ‖x‖)^2 • J.adjoint (J (E.compLp v x)) at hw
    simp only [m,y,c,smul_add,add_sub_cancel_right,hw,he,hd]
    rw [←Complex.coe_smul,inner_smul_left,J.adjoint_inner_left,←Complex.coe_smul,inner_smul_left,
      ←Complex.coe_smul,inner_smul_right]
    simp
    simp only [←Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    ring
  rw [trace]
  simpa only [zero_sub] using angular_drift_pair m y c mm my mc hζ

end ThermalCrystals.Ground.ColumnRegularity
