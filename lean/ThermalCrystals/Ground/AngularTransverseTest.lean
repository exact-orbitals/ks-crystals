module

public import ThermalCrystals.Ground.AngularTestKinetic

/-! # The transverse derivative in the original squared angular test -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ContDiff InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.ColumnRegularity

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "X" => (volume : Measure Phys)

private theorem transverse_square (J : H →L[ℂ] H) (d e : H) (g : ℝ) :
    (inner ℂ (g^2 • (J.adjoint (J d) + (2:ℝ) • J.adjoint e)) d).re =
      ‖g • (J d+e)‖^2 - ‖g • e‖^2 := by
  let := InnerProductSpace.rclikeToReal ℂ H
  have sc (s : ℝ) (v w : H) : (inner ℂ (s • v) w).re = s*(inner ℂ v w).re := by
    rw [←Complex.coe_smul,inner_smul_left]; simp
  rw [sc,inner_add_left,Complex.add_re,sc,J.adjoint_inner_left,J.adjoint_inner_left]
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,@norm_add_sq_real H]
  rw [real_inner_comm e (J d), show (inner ℂ (J d) (J d)).re=‖J d‖^2 from @inner_self_eq_norm_sq ℂ H _ _ _ _]
  change _ = g^2*(‖J d‖^2+2*(inner ℂ e (J d)).re+‖e‖^2)-g^2*‖e‖^2
  ring

/-- For A transverse graph derivative d, the first argument is the derivative
of the original squared test and the second is the derivative of the original column.
Only the Leibniz rule for the real squared mask is needed from the transverse fibre.
The right-hand side uses the derivative of the once-masked column and the cutoff loss. -/
theorem angularChart_transverse_test (k : ℕ) (u w : Lp F 2 X) (g : ℝ → ℝ)
    (hg : MemLp (fun x : Phys => g ‖x‖) ∞ X) (E d : F →L[ℂ] H)
    (B : F →L[ℂ] F) (J J' : H →L[ℂ] H)
    (leibniz : ∀ z, d (B z) = J.adjoint (J (d z)) + (2:ℝ) • J.adjoint (J' (E z)))
    (test : ⇑w =ᵐ[X] fun x => (g ‖x‖)^2 • B (angularTail k u x)) :
    let v := angularTail k u
    let y := fun x : Phys => J (d (v x)) + J' (E (v x))
    let cost := fun x : Phys => J' (E (v x))
    (inner ℂ (d.compLp w) (d.compLp u)).re =
      (∫ x : Phys, ‖g ‖x‖ • y x‖^2) - ∫ x : Phys, ‖g ‖x‖ • cost x‖^2 := by
  intro v y cost
  let M := d.comp B
  have test' : ⇑(d.compLp w) =ᵐ[X] fun x => (g ‖x‖)^2 • M (v x) := by
    filter_upwards [d.coeFn_compLp w,test] with x hx he
    rw [hx,he,d.map_smul_of_tower];rfl
  have hm : ⇑(d.compLp w) =ᵐ[X] fun x => (g ‖x‖)^2 • ContinuousLinearMap.id ℂ H (angularTail k (M.compLp u) x) := by
    rw [angularTail_compLp_between]
    filter_upwards [test',M.coeFn_compLp v] with x hx he
    change _ = (g ‖x‖)^2 • M.compLp v x
    rw [he,hx]
  have fixed := angularTail_fixed_of_radial k (M.compLp u) (d.compLp w) (ContinuousLinearMap.id ℂ H)
    (fun r => (g r)^2) hm
  have eq : inner ℂ (d.compLp w) (d.compLp u) = inner ℂ (d.compLp w) (d.compLp v) := by
    calc _ = inner ℂ (angularTail k (d.compLp w)) (d.compLp u) := by rw [fixed]
         _ = _ := by rw [inner_angularTail_left,angularTail_compLp_between]
  have m1 := J.comp_memLp' (d.comp_memLp v)
  have m2 := J'.comp_memLp' (E.comp_memLp v)
  have my : MemLp (fun x : Phys => g ‖x‖ • y x) 2 X := hg.smul (m1.add m2)
  have mc : MemLp (fun x : Phys => g ‖x‖ • cost x) 2 X := hg.smul m2
  have reInt : (inner ℂ (d.compLp w) (d.compLp v)).re = ∫ x, (inner ℂ (d.compLp w x) (d.compLp v x)).re := by
    rw [L2.inner_def]
    exact (integral_re (L2.integrable_inner (𝕜:=ℂ) (d.compLp w) (d.compLp v))).symm
  rw [eq,reInt,
    ←integral_sub ((memLp_two_iff_integrable_sq_norm my.aestronglyMeasurable).mp my)
      ((memLp_two_iff_integrable_sq_norm mc.aestronglyMeasurable).mp mc)]
  apply integral_congr_ae
  filter_upwards [test',d.coeFn_compLp v] with x hw hd
  rw [hw,hd]
  change (inner ℂ ((g ‖x‖)^2 • d (B (v x))) (d (v x))).re = _
  rw [leibniz]
  exact transverse_square J (d (v x)) (J' (E (v x))) (g ‖x‖)

end ThermalCrystals.Ground.ColumnRegularity
