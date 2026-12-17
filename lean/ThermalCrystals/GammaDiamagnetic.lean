import ThermalCrystals.QuotientCovGradient
import ThermalCrystals.QuotientInverse

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal ComplexConjugate
noncomputable section
namespace ThermalCrystals.GammaGround
open ThermalCrystals.Quotient

private abbrev Modes := Fin 3 → ℤ
private def wave (b t : ℝ) : ℂ := Complex.exp (I * ((b*t : ℝ) : ℂ))
private def symbol (b t : ℝ) : ℂ := (t : ℂ)⁻¹ * (wave b t - 1)
private lemma wave_norm (b t : ℝ) : ‖wave b t‖ = 1 := by
  rw [wave, mul_comm, Complex.norm_exp_ofReal_mul_I]
private lemma symbol_le (b t : ℝ) : ‖symbol b t‖ ≤ ‖b‖ := by
  by_cases ht : t = 0
  · simp [symbol, ht]
  rw [symbol, norm_mul, norm_inv, Complex.norm_real]
  calc
    _ ≤ ‖t‖⁻¹ * ‖b*t‖ := mul_le_mul_of_nonneg_left Real.norm_exp_I_mul_ofReal_sub_one_le (by positivity)
    _ = _ := by rw [norm_mul]; field_simp [norm_ne_zero_iff.mpr ht]
private lemma symbol_lim (b : ℝ) :
    Tendsto (fun t => ‖symbol b t‖) (𝓝[≠] 0) (𝓝 ‖b‖) := by
  let z : ℂ := I * (b : ℂ)
  have hd : HasDerivAt (fun t : ℝ => Complex.exp (t • z)) z 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const z).cexp
  simpa [slope_def_module, symbol, wave, z, Complex.real_smul, mul_comm, mul_left_comm, mul_assoc]
    using hd.tendsto_slope.norm

private def step (L : Lattice) (i : Fin 3) (t : ℝ) : Cell :=
  fun j => (-(L.A⁻¹ j i * t) : ℝ)
private lemma character_step (L : Lattice) (i : Fin 3) (t : ℝ) (n : Modes) :
    UnitAddTorus.mFourier (-n) (step L i t) = wave (L.momentum 0 n i) t := by
  change (∏ j, fourier (-n j) ((-(L.A⁻¹ j i * t) : ℝ) : UnitAddCircle)) = _
  simp_rw [fourier_coe_apply]
  rw [← Complex.exp_sum, wave]
  congr 1
  simp only [Lattice.momentum, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Pi.zero_apply, add_zero, Fin.sum_univ_three]
  push_cast
  ring

private lemma coeff_tr (f : Cell → ℂ) (y : Cell) (n : Modes) :
    coeff (fun x => f (x-y)) n = UnitAddTorus.mFourier (-n) y * coeff f n := by
  let : μcell.IsAddRightInvariant := by unfold μcell; infer_instance
  have h (x : Cell) : UnitAddTorus.mFourier (-n) (x+y) =
      UnitAddTorus.mFourier (-n) x * UnitAddTorus.mFourier (-n) y := by
    simp [UnitAddTorus.mFourier, fourier_apply, Pi.add_apply, AddCircle.toCircle_add, Finset.prod_mul_distrib]
  unfold coeff
  rw [← integral_add_right_eq_self (μ := μcell) (fun x => UnitAddTorus.mFourier (-n) x * f (x-y)) y]
  simp only [add_sub_cancel_right, h]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  ring

private def diff (L : Lattice) (κ : Fin 3 → ℝ) (f : Cell → ℂ) (i : Fin 3) (t : ℝ) : Cell → ℂ :=
  (t:ℂ)⁻¹ • (wave (L.momentum κ 0 i) t • (fun x => f (x-step L i t)) - f)
private lemma diff_mem (L : Lattice) (κ : Fin 3 → ℝ) {f : Cell → ℂ} (hf : MemLp f 2 μcell)
    (i : Fin 3) (t : ℝ) : MemLp (diff L κ f i t) 2 μcell :=
  (((hf.comp_measurePreserving (Quotient.mp_translate _)).const_smul _).sub hf).const_smul _
private lemma diff_coeff (L : Lattice) (κ : Fin 3 → ℝ) {f : Cell → ℂ} (hf : MemLp f 2 μcell)
    (i : Fin 3) (t : ℝ) (n : Modes) :
    coeff (diff L κ f i t) n = symbol (L.momentum κ n i) t * coeff f n := by
  have htr : MemLp (fun x => f (x-step L i t)) 2 μcell := hf.comp_measurePreserving (Quotient.mp_translate (step L i t))
  let w := wave (L.momentum κ 0 i) t
  have hphase : w * wave (L.momentum 0 n i) t = wave (L.momentum κ n i) t := by
    unfold w wave
    rw [← Complex.exp_add]
    congr 1
    simp only [Lattice.momentum, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Pi.zero_apply, Int.cast_zero, add_zero, zero_add, Fin.sum_univ_three]
    push_cast
    ring
  change coeff ((t:ℂ)⁻¹ • (w • (fun x => f (x-step L i t)) - f)) n = _
  rw [coeff_smul ((htr.const_smul w).sub hf), sub_eq_add_neg, show -f = (-1:ℂ) • f by simp,
    coeff_add (htr.const_smul w) (hf.const_smul _), coeff_smul htr, coeff_smul hf, coeff_tr,
    character_step, symbol, ← hphase]
  ring

private lemma gradient_squares (L : Lattice) (κ : Fin 3 → ℝ) {f : Cell → ℂ}
    (hf : MemH1 f) (i : Fin 3) :
    HasSum (fun n : Modes => (L.momentum κ n i)^2 * ‖coeff f n‖^2)
      (∫ x, ‖covGrad L κ hf i x‖^2 ∂μcell) := by
  simpa only [coeff_covGrad, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs] using parseval (Lp.memLp (covGrad L κ hf i))

theorem modulus_memH1 {f : Cell → ℂ} (hf : MemH1 f) : MemH1 (fun x => (‖f x‖ : ℂ)) := by
  apply memH1_of_translation_bound (g := f) (K := 1) (hf.1.norm.ofReal) hf
  intro y
  filter_upwards with x
  change ‖((‖f (x-y)‖ : ℝ) : ℂ) - ((‖f x‖ : ℝ) : ℂ)‖ ≤ 1 * _
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, one_mul]
  exact abs_norm_sub_norm_le (f (x-y)) (f x)

/-- The physical Cartesian diamagnetic inequality for any reciprocal lattice momentum. -/
theorem modulus_partial_energy_le (L : Lattice) (κ : Fin 3 → ℝ) {f : Cell → ℂ} (hf : MemH1 f)
    (i : Fin 3) : (∫ x, ‖covGrad L 0 (modulus_memH1 hf) i x‖^2 ∂μcell) ≤
      ∫ x, ‖covGrad L κ hf i x‖^2 ∂μcell := by
  let a := fun x => (‖f x‖ : ℂ)
  let E := ∫ x, ‖covGrad L κ hf i x‖^2 ∂μcell
  have ha : MemH1 a := modulus_memH1 hf
  have hzero : L.momentum 0 0 i = 0 := by simp [Lattice.momentum, Matrix.mulVec, dotProduct]
  have hb (t : ℝ) : (∫ x, ‖diff L 0 a i t x‖^2 ∂μcell) ≤ E := by
    calc
      _ ≤ ∫ x, ‖diff L κ f i t x‖^2 ∂μcell := by
        apply integral_mono_ae ((diff_mem L 0 ha.1 i t).integrable_norm_pow (by decide))
          ((diff_mem L κ hf.1 i t).integrable_norm_pow (by decide))
        filter_upwards with x
        apply pow_le_pow_left₀ (norm_nonneg _)
        simp only [diff, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, norm_mul, hzero]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        have h := abs_norm_sub_norm_le (wave (L.momentum κ 0 i) t * f (x-step L i t)) (f x)
        rw [show wave 0 t = 1 by simp [wave], one_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        simpa only [norm_mul, wave_norm, one_mul] using h
      _ ≤ E := by
        dsimp only [E]
        rw [← (parseval (diff_mem L κ hf.1 i t)).tsum_eq, ← (gradient_squares L κ hf i).tsum_eq]
        apply (parseval (diff_mem L κ hf.1 i t)).summable.tsum_le_tsum _ (gradient_squares L κ hf i).summable
        intro n
        rw [diff_coeff L κ hf.1, norm_mul, mul_pow]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) (symbol_le (L.momentum κ n i) t) 2
  rw [← (gradient_squares L 0 ha i).tsum_eq]
  apply (gradient_squares L 0 ha i).summable.tsum_le_of_sum_le
  intro S
  have hbound (t : ℝ) :
      (∑ n ∈ S, ‖symbol (L.momentum 0 n i) t‖^2 * ‖coeff a n‖^2) ≤ E := by
    have hp := parseval (diff_mem L 0 ha.1 i t)
    refine le_trans ?_ (hb t)
    rw [← hp.tsum_eq]
    simpa only [diff_coeff L 0 ha.1, norm_mul, mul_pow] using
      hp.summable.sum_le_tsum S (fun n _ => sq_nonneg ‖coeff (diff L 0 a i t) n‖)
  have hlim := tendsto_finsetSum S (fun n _ =>
    ((symbol_lim (L.momentum 0 n i)).pow 2).mul_const (‖coeff a n‖^2))
  simpa only [Real.norm_eq_abs, sq_abs] using le_of_tendsto' hlim hbound

end ThermalCrystals.GammaGround
