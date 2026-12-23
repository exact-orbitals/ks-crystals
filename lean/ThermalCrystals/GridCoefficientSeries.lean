module

public import ThermalCrystals.Uniqueness.Fourier

/-! Fourier coefficients of real functions on the cell. -/

open MeasureTheory Filter
open scoped ENNReal ComplexConjugate
@[expose] public noncomputable section
namespace ThermalCrystals.Hydrodynamic

/-- The Fourier coefficient of a real function. -/
abbrev mode (f : Cell → ℝ) (k : Fin 3 → ℤ) : ℂ := coeff (fun x => (f x : ℂ)) k

theorem mode_smul (d : ℝ) (f : Cell → ℝ) (k : Fin 3 → ℤ) :
    mode (fun x => d*f x) k = (d:ℂ) * mode f k := by
  simp only [mode, coeff, Complex.ofReal_mul, ←integral_const_mul]
  apply integral_congr_ae; filter_upwards with x; ring

theorem mode_add {f h : Cell → ℝ} (hf : Integrable f μcell) (hh : Integrable h μcell) (k : Fin 3 → ℤ) :
    mode (fun x => f x+h x) k = mode f k + mode h k := by
  simp only [mode, coeff, Complex.ofReal_add,mul_add]
  apply integral_add <;> apply Integrable.bdd_mul _ (UnitAddTorus.mFourier (-k)).continuous.aestronglyMeasurable (Eventually.of_forall fun x => (norm_mFourier_apply _ _).le)
  · exact hf.ofReal
  · exact hh.ofReal

theorem mode_congr {f h : Cell → ℝ} (he : f =ᵐ[μcell] h) (k : Fin 3 → ℤ) : mode f k = mode h k :=
  coeff_congr_ae (he.mono fun _ he => congrArg Complex.ofReal he) k

/-- Integrable functions with the same Fourier coefficients agree almost everywhere. -/
theorem eq_ae_of_mode {f h : Cell → ℝ} (hf : Integrable f μcell) (hh : Integrable h μcell)
    (he : ∀ k, mode f k = mode h k) : f =ᵐ[μcell] h := by
  have hs := hf.sub hh
  have hz := Uniqueness.ae_zero_of_coeff_zero (f := fun x => ((f x-h x : ℝ):ℂ)) hs.ofReal (by
    intro k
    have ha := mode_add hf (hh.const_mul (-1)) k
    rw [mode_smul,he k] at ha
    simpa [mode,sub_eq_add_neg] using ha)
  filter_upwards [hz] with x hx
  change ((f x-h x : ℝ):ℂ) = 0 at hx
  exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hx)

end ThermalCrystals.Hydrodynamic
