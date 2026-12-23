module

public import ThermalCrystals.GridCoefficientSeries

/-! Continuous spatial Fourier tests for real cell fields. -/

@[expose] public noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ThermalCrystals.Hydrodynamic

/-- The `n`-th Fourier coefficient on the unit cell, as a continuous linear functional of a real
`Lᵖ` function, `1 ≤ p`. -/
def realLpMode (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : Fin 3 → ℤ) : Lp ℝ p μcell →L[ℝ] ℂ := by
  let T : Lp ℝ p μcell →ₗ[ℝ] ℂ :=
    { toFun := fun u => mode u n
      map_add' := fun u v => (mode_congr (Lp.coeFn_add u v) n).trans
        (mode_add ((Lp.memLp u).integrable (Fact.out : 1 ≤ p)) ((Lp.memLp v).integrable (Fact.out : 1 ≤ p)) n)
      map_smul' := fun c u => (mode_congr (Lp.coeFn_smul c u) n).trans (mode_smul c u n) }
  refine T.mkContinuous 1 (fun u => ?_)
  change ‖∫ x, UnitAddTorus.mFourier (-n) x * (u x : ℂ) ∂μcell‖ ≤ 1 * ‖u‖
  calc
    _ ≤ ∫ x, ‖UnitAddTorus.mFourier (-n) x * (u x : ℂ)‖ ∂μcell := norm_integral_le_integral_norm _
    _ = ∫ x, ‖u x‖ ∂μcell := by simp only [norm_mul, norm_mFourier_apply, one_mul, Complex.norm_real]
    _ ≤ _ := by
      rw [one_mul, ← lpNorm_one_eq_integral_norm (Lp.memLp u).aestronglyMeasurable, ← toReal_eLpNorm]
      exact ENNReal.toReal_mono (Lp.memLp u).ne
        (eLpNorm_le_eLpNorm_of_exponent_le (Fact.out : 1 ≤ p))

end ThermalCrystals.Hydrodynamic
