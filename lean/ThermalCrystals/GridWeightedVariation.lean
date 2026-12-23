module

public import ThermalCrystals.ProfileDensityMatrixOperator
public import Mathlib.Analysis.Normed.Lp.PiLp

/-! Multiplication by `√σ` on `L²` of the cell. For `σ = vol · ρ` its norm is the `L²` norm
weighted with the density `ρ`. -/

open MeasureTheory Filter Topology Complex
open scoped ENNReal InnerProductSpace

@[expose] public noncomputable section

namespace ThermalCrystals.GridMinimizer

/-- Multiplication by `√σ` as a bounded operator on `L²` of the cell, for `σ ≤ M`. -/
def rootMultiplier (σ : Cell → ℝ) (hσm : AEStronglyMeasurable σ μcell)
    (M : ℝ) (hM : ∀ θ, σ θ ≤ M) : CellHilbert →L[ℝ] CellHilbert :=
  ({ toFun := fun f => (root_mul_memLp hσm hM (Lp.memLp f)).toLp
        (fun θ => (Real.sqrt (σ θ) : ℂ) * f θ)
     map_add' := by
       intro f g
       apply Lp.ext
       filter_upwards [(root_mul_memLp hσm hM (Lp.memLp (f + g))).coeFn_toLp,
         Lp.coeFn_add f g,
         Lp.coeFn_add
           ((root_mul_memLp hσm hM (Lp.memLp f)).toLp _)
           ((root_mul_memLp hσm hM (Lp.memLp g)).toLp _),
         (root_mul_memLp hσm hM (Lp.memLp f)).coeFn_toLp,
         (root_mul_memLp hσm hM (Lp.memLp g)).coeFn_toLp] with θ hfg ha hb hf hg
       simp only [Pi.add_apply] at ha hb
       rw [hfg, ha, hb, hf, hg]
       exact mul_add _ _ _
     map_smul' := by
       intro c f
       simp only [RingHom.id_apply]
       apply Lp.ext
       filter_upwards [(root_mul_memLp hσm hM (Lp.memLp (c • f))).coeFn_toLp,
         Lp.coeFn_smul c f,
         Lp.coeFn_smul c ((root_mul_memLp hσm hM (Lp.memLp f)).toLp _),
         (root_mul_memLp hσm hM (Lp.memLp f)).coeFn_toLp] with θ hcf ha hb hf
       rw [hcf, ha, hb]
       simp only [Pi.smul_apply]
       rw [hf]
       simp [mul_left_comm] } : CellHilbert →ₗ[ℝ] CellHilbert).mkContinuous
    (Real.sqrt M) (fun f => by
      change ‖(root_mul_memLp hσm hM (Lp.memLp f)).toLp
        (fun θ => (Real.sqrt (σ θ) : ℂ) * f θ)‖ ≤ Real.sqrt M * ‖f‖
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [(root_mul_memLp hσm hM (Lp.memLp f)).coeFn_toLp] with θ hθ
      rw [hθ, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hM θ)) (norm_nonneg _))

theorem rootMultiplier_coe (σ : Cell → ℝ) (hσm : AEStronglyMeasurable σ μcell)
    (M : ℝ) (hM : ∀ θ, σ θ ≤ M) (f : CellHilbert) :
    (rootMultiplier σ hσm M hM f : Cell → ℂ) =ᵐ[μcell]
      fun θ => (Real.sqrt (σ θ) : ℂ) * f θ :=
  (root_mul_memLp hσm hM (Lp.memLp f)).coeFn_toLp

theorem rootMultiplier_norm_le (σ : Cell → ℝ) (hσm : AEStronglyMeasurable σ μcell)
    (M : ℝ) (hM : ∀ θ, σ θ ≤ M) (f : CellHilbert) :
    ‖rootMultiplier σ hσm M hM f‖ ≤ Real.sqrt M * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [rootMultiplier_coe σ hσm M hM f] with θ hθ
  rw [hθ, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hM θ)) (norm_nonneg _)

theorem cellHilbert_norm_sq (f : CellHilbert) :
    ‖f‖ ^ 2 = ∫ θ, ‖f θ‖ ^ 2 ∂μcell := by
  calc
    _ = (inner ℂ f f).re := norm_sq_eq_re_inner (𝕜 := ℂ) f
    _ = ∫ θ, (inner ℂ (f θ) (f θ)).re ∂μcell := by
      rw [L2.inner_def]
      exact (integral_re (L2.integrable_inner (𝕜 := ℂ) f f)).symm
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun θ => (norm_sq_eq_re_inner (𝕜 := ℂ) (f θ)).symm

/-- The squared norm of `√σ f` is `∫ σ |f|²`. -/
theorem rootMultiplier_norm_sq (σ : Cell → ℝ) (hσ0 : ∀ θ, 0 ≤ σ θ)
    (hσm : AEStronglyMeasurable σ μcell) (M : ℝ) (hM : ∀ θ, σ θ ≤ M)
    (f : CellHilbert) :
    ‖rootMultiplier σ hσm M hM f‖ ^ 2 = ∫ θ, σ θ * ‖f θ‖ ^ 2 ∂μcell := by
  rw [cellHilbert_norm_sq]
  apply integral_congr_ae
  filter_upwards [rootMultiplier_coe σ hσm M hM f] with θ hθ
  rw [hθ, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hσ0 θ)]

end ThermalCrystals.GridMinimizer
