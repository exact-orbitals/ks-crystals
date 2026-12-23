module

public import ThermalCrystals.Ground.AngularOriginalAction

/-! # Real energy terms of the primitive angular chart equation -/

@[expose] public noncomputable section
open MeasureTheory
namespace ThermalCrystals.Ground.ColumnRegularity
variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}
local notation "μ" => (volume : Measure Phys)

omit [CompleteSpace Q] in
/-- Real part of the tested original equation with the two kinetic halves, signed
pole, transverse drift and scalar gauge shift in the energy normalization. -/
theorem angularAction_real [TopologicalSpace.SeparableSpace H]
    (A : Phys → Q →L⋆[ℂ] Q →L[ℂ] ℂ) (E : Q →L[ℂ] H) (dy : Fin n → Q →L[ℂ] H)
    (dr : Q →L[ℂ] H) (u : Lp Q 2 μ) (du : Fin 3 → Lp H 2 μ)
    (weak : HasHilbertWeakGradient (E.compLp u) (fun i => du i))
    (Z ζ κ : ℝ) (w : ProductChartGraph 3 Q H) :
    (angularAction A E dy dr u du Z ζ κ w).re =
      (∑ j, (inner ℂ (w.2 j) (du j)).re)/2 +
      (∑ j, (inner ℂ ((dy j).compLp w.1) ((dy j).compLp u)).re)/2 + (∫ x, A x (w.1 x) (u x)).re +
      ζ*(inner ℂ (E.compLp w.1) (dr.compLp u)).re -
      (∫ x : Phys, Z*(inner ℂ (E.compLp w.1 x) (E.compLp u x)).re/‖x‖) - κ*(inner ℂ (E.compLp w.1) (E.compLp u)).re := by
  obtain ⟨p,hp,act⟩ := angular_original_pole_vector (E.compLp u) du weak
  have em : Z*(inner ℂ (E.compLp w.1) p).re = ∫ x : Phys, Z*(inner ℂ (E.compLp w.1 x) (E.compLp u x)).re/‖x‖ := by
    have re : (inner ℂ (E.compLp w.1) p).re = ∫ x, (inner ℂ (E.compLp w.1 x) (p x)).re := by
      rw [L2.inner_def];exact (integral_re (L2.integrable_inner (𝕜:=ℂ) (E.compLp w.1) p)).symm
    rw [re,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hp] with x hx
    rw [hx,←Complex.coe_smul,inner_smul_right]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    ring
  rw [←em]
  simp only [angularAction,←act,Complex.sub_re,Complex.add_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.re_sum]
  norm_num
  ring

end ThermalCrystals.Ground.ColumnRegularity
