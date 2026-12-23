module

public import ThermalCrystals.CriticalCellSobolev
public import ThermalCrystals.QuotientProducts
public import ThermalCrystals.FourierCoefficients

/-! # One row of Fourier coefficients

One row of Fourier coefficients defines an `H¹` function on the unit cell. The Fourier
coefficients of its square are the correlations of the row, and the square is in `L³`. -/

@[expose] public noncomputable section
open MeasureTheory Complex
open scoped ComplexConjugate ENNReal
namespace ThermalCrystals.ForceBalance
local notation "Mode" => Fin 3 → ℤ

private def rowWave (a : Mode → ℂ) (h : Summable fun n => ‖a n‖^2) : Lp ℂ 2 μcell :=
  (UnitAddTorus.mFourierBasis (d:=Fin 3)).repr.symm
    ⟨a,memℓp_gen (by simpa only [ENNReal.toReal_ofNat,Real.rpow_ofNat] using h)⟩

private theorem row_coeff (a : Mode → ℂ) (h : Summable fun n => ‖a n‖^2) (n : Mode) :
    coeff (rowWave a h) n = a n := by
  rw [coeff_coeFn_eq_repr,rowWave,LinearIsometryEquiv.apply_symm_apply]

/-- The Fourier coefficients of `|f|²` are the correlations of those of `f`. -/
theorem square_coeff_correlation (f : Lp ℂ 2 μcell) (k : Mode) :
    HasSum (fun n => conj (coeff f (n+k))*coeff f n) (coeff (fun x => (‖f x‖^2:ℝ)) (-k)) := by
  have h := Quotient.hasSum_coeff_mul (Lp.memLp f) (show MemLp (fun x => conj (f x)) 2 μcell from (Lp.memLp f).star) (-k)
  have eqn : (fun x => f x*conj (f x)) = fun x => ((‖f x‖^2:ℝ):ℂ) :=
    funext fun x => by rw [mul_comm,Complex.conj_mul',Complex.ofReal_pow]
  rw [eqn] at h
  apply h.congr_fun
  intro n
  rw [coeff_conj,show -(-k-n)=n+k by abel,mul_comm]

/-- The square of the function with the Fourier coefficients `a` is in `L³`, with norm at most a
constant times `∑ (1 + |n|²) |a_n|²`. The constant does not depend on the row. -/
theorem exists_square_row_bound :
    ∃ C > (0:ℝ), ∀ (a : Mode → ℂ)
      (_H : Summable fun n => (1+∑ i,(n i:ℝ)^2)*‖a n‖^2),
      ∃ W : Cell → ℝ, Measurable W ∧ (∀ x, 0≤W x) ∧
        MemLp W 3 μcell ∧ lpNorm W 3 μcell ≤ C*(∑' n, (1+∑ i,(n i:ℝ)^2)*‖a n‖^2) ∧
        ∀ k : Mode, HasSum (fun n => conj (a (n+k))*a n) (coeff (fun x => (W x:ℂ)) (-k)) := by
  obtain ⟨D,hd,d⟩ := fourier_h1_lpNorm_six
  refine ⟨D^2,sq_pos_of_pos hd,?_⟩
  intro a H
  let E := ∑' n, (1+∑ i,(n i:ℝ)^2)*‖a n‖^2
  have pos : 0 ≤ E := tsum_nonneg fun _ => by positivity
  have s : Summable fun n => ‖a n‖^2 := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n =>
    le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))) H
  let f := rowWave a s
  have F : MemH1 f := ⟨Lp.memLp f,by simpa only [f,row_coeff] using H⟩
  obtain ⟨six,bd⟩ := d f F
  change lpNorm f 6 μcell ≤ D*Real.sqrt (∑' n, (1+∑ i,(n i:ℝ)^2)*‖coeff f n‖^2) at bd
  simp only [f,row_coeff] at bd
  let W x := ‖f x‖^2
  have wm : Measurable W := (Lp.stronglyMeasurable f).measurable.norm.pow_const 2
  have norm : eLpNorm W 3 μcell = (eLpNorm f 6 μcell)^2 := by
    have h := eLpNorm_norm_rpow (p:=3) f (Lp.aestronglyMeasurable f) (by norm_num : (0:ℝ)<2)
    norm_num only [ENNReal.ofReal_ofNat,Real.rpow_ofNat,ENNReal.rpow_ofNat,show (3:ℝ≥0∞)*2=6 by norm_num] at h
    exact h
  have m : MemLp W 3 μcell := by
    rw [memLp_iff,norm]
    exact ENNReal.pow_lt_top six.eLpNorm_lt_top
  have Wnorm : lpNorm W 3 μcell = (lpNorm f 6 μcell)^2 := by
    rw [← toReal_eLpNorm,norm,ENNReal.toReal_pow,toReal_eLpNorm]
  refine ⟨W,wm,fun _ => sq_nonneg _,m,?_,fun k => ?_⟩
  · rw [Wnorm]
    exact (pow_le_pow_left₀ lpNorm_nonneg bd 2).trans_eq (by rw [mul_pow,Real.sq_sqrt pos])
  · simpa only [f,row_coeff,W] using square_coeff_correlation f k

end ThermalCrystals.ForceBalance
