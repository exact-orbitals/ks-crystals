import ThermalCrystals.Ground.PhysicalDilationUnmaskedTensor
import ThermalCrystals.Ground.GenericConormalAdjointGradient
import ThermalCrystals.Ground.GenericConormalGraphFamily

/-! # The primary Coulomb source of the original localized row -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground
open LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal
local notation "μ" => (volume : Measure Phys)
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]

/-- The positive primary Coulomb term appearing on the right of the parent kinetic equation. -/
def parentPrimaryPole (Z : ℝ) (u : Column 3 H) : Column 3 H := jetColumn (fun x : Phys => Z • (‖x‖⁻¹ • u x))

theorem parentPrimaryPole_ae (Z : ℝ) (u : Column 3 H) (g : Fin 3 → Column 3 H)
    (weak : HasHilbertWeakGradientN u (fun j => g j)) :
    ⇑(parentPrimaryPole Z u)=ᵐ[μ] fun x : Phys => Z • (‖x‖⁻¹ • u x) :=
  jetColumn_ae ((column_div_radius_memLp (Lp.memLp u) (fun j => Lp.memLp (g j))
    (hasHilbertWeakGradientN_three_iff.mp weak)).const_smul Z)

/-- Three-dimensional Hardy on the actual gated, primary-localized column.
Its gradient includes exactly the primary cutoff derivative and the observed
original gradient. The spectator operator acts on both terms. -/
theorem parentPrimaryPole_masked_cost (Z : ℝ) (u : Column 3 H) (g : Fin 3 → Column 3 H)
    (weak : HasHilbertWeakGradientN u (fun j => g j)) (η : Cutoff 3) (M : H →L[ℝ] H) :
    let src := M.compLpL 2 μ (cutColumn η (parentPrimaryPole Z u))
    let derivative := fun j => M.compLpL 2 μ (cutColumn (cutDeriv j η) u+cutColumn η (g j))
    (∫ x : Phys, ‖src x‖^2) ≤ 4*Z^2*∑ j, ∫ x : Phys, ‖derivative j x‖^2 := by
  intro src derivative
  let w := cutColumn η u
  let v := M.compLpL 2 μ w
  let g' := fun j => cutColumn (cutDeriv j η) u+cutColumn η (g j)
  have dw := cutColumn_gradient η u g weak
  have dv : HasHilbertWeakGradientN v (fun i => derivative i) :=
    weakGradient_congr_ae (HasHilbertWeakGradientN.map_real M dw (Lp.memLp w) (fun j => Lp.memLp (g' j)))
      (M.coeFn_compLpL w).symm (fun j => (M.coeFn_compLpL (g' j)).symm)
  have hardy := hardy_hilbert_integral (0:Phys) (Lp.memLp v) (fun i => Lp.memLp (derivative i)) (hasHilbertWeakGradientN_three_iff.mp dv)
  have val : ∀ᵐ x ∂μ, src x=Z • (‖x‖⁻¹ • v x) := by
    filter_upwards [M.coeFn_compLpL (cutColumn η (parentPrimaryPole Z u)),M.coeFn_compLpL w,
      cutColumn_ae η (parentPrimaryPole Z u),cutColumn_ae η u,parentPrimaryPole_ae Z u g weak] with x a b c d e
    change src x=M (cutColumn η (parentPrimaryPole Z u) x) at a
    change v x=M (w x) at b
    rw [a,b,c,show w x=η x • u x from d,e]
    simp only [map_smul,smul_smul]
    congr 1
    ring
  have ident : (∫ x : Phys, ‖src x‖^2)=Z^2 * ∫ x : Phys, ‖v x‖^2/‖x‖^2 := by
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [val] with x hx
    rw [hx,norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,sq_abs,norm_inv,Real.norm_eq_abs,abs_norm,inv_pow]
    ring
  have inte (j : Fin 3) := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (derivative j))).mp (Lp.memLp (derivative j))
  simp only [sub_zero] at hardy
  rw [integral_finsetSum _ (fun j _ => inte j)] at hardy
  rw [ident]
  nlinarith only [mul_le_mul_of_nonneg_left hardy (sq_nonneg Z)]
namespace ColumnEngine.ConormalGraphFamily
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {E : F →L[ℂ] H} {N : ℕ}

end ColumnEngine.ConormalGraphFamily
end ThermalCrystals.Ground
