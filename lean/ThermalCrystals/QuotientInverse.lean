import ThermalCrystals.H1Basics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Positive reciprocals in the cell's Fourier H¹ space

The normalized difference quotient in each coordinate has Fourier multiplier
`(exp(i n t) - 1) / t`. Its absolute value is at most `|n|`, and tends to that
value as `t → 0`. Parseval and finite partial sums transfer pointwise Lipschitz
difference bounds to Fourier H¹, including the reciprocal above a positive floor.
-/

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal ComplexConjugate
noncomputable section
namespace ThermalCrystals.Quotient

private abbrev Modes := Fin 3 → ℤ
private def step (i : Fin 3) (t : ℝ) : Cell :=
  Pi.single i ((-(t / (2 * Real.pi)) : ℝ) : UnitAddCircle)

private def multiplier (k : ℤ) (t : ℝ) : ℂ :=
  (t : ℂ)⁻¹ * (Complex.exp (Complex.I * ((k:ℝ)*t : ℝ)) - 1)

private theorem multiplier_le (k : ℤ) (t : ℝ) : ‖multiplier k t‖ ≤ ‖(k:ℝ)‖ := by
  by_cases ht : t = 0
  · simp [multiplier, ht]
  rw [multiplier, norm_mul, norm_inv, Complex.norm_real]
  calc
    _ ≤ ‖t‖⁻¹ * ‖(k:ℝ)*t‖ := mul_le_mul_of_nonneg_left Real.norm_exp_I_mul_ofReal_sub_one_le (by positivity)
    _ = _ := by rw [norm_mul]; field_simp [norm_ne_zero_iff.mpr ht]

private theorem tendsto_multiplier_norm (k : ℤ) :
    Tendsto (fun t : ℝ => ‖multiplier k t‖) (𝓝[≠] 0) (𝓝 ‖(k:ℝ)‖) := by
  let z : ℂ := Complex.I * (k : ℂ)
  have hd : HasDerivAt (fun t : ℝ => Complex.exp (t • z)) z 0 := by
    have h := ((hasDerivAt_id (0:ℝ)).smul_const z).cexp
    simpa using h
  have ht := hd.tendsto_slope.norm
  simpa [slope_def_module, multiplier, z, Complex.real_smul, mul_comm, mul_left_comm, mul_assoc] using ht

private theorem character_add (n : Modes) (x y : Cell) :
    UnitAddTorus.mFourier n (x+y) = UnitAddTorus.mFourier n x * UnitAddTorus.mFourier n y := by
  simp [UnitAddTorus.mFourier, fourier_apply, Pi.add_apply, AddCircle.toCircle_add,
    Finset.prod_mul_distrib]

private theorem character_step (n : Modes) (i : Fin 3) (t : ℝ) :
    UnitAddTorus.mFourier (-n) (step i t) = Complex.exp (Complex.I * ((n i:ℝ)*t : ℝ)) := by
  change (∏ j, fourier (-n j) ((step i t) j)) = _
  rw [Finset.prod_eq_single i]
  · simp only [step, Pi.single_eq_same, fourier_coe_apply, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_intCast, Complex.ofReal_one, div_one,
      Int.cast_neg]
    congr 1
    have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  · intro j _ hji
    simp [step, Pi.single_eq_of_ne hji]
  · simp

theorem mp_translate (y : Cell) : MeasurePreserving (fun x : Cell => x-y) μcell μcell := by
  let : μcell.IsAddRightInvariant := by unfold μcell; infer_instance
  simpa only [sub_eq_add_neg] using measurePreserving_add_right μcell (-y)

private theorem coeff_translate (f : Cell → ℂ) (y : Cell) (n : Modes) :
    coeff (fun x => f (x-y)) n = UnitAddTorus.mFourier (-n) y * coeff f n := by
  let : μcell.IsAddRightInvariant := by unfold μcell; infer_instance
  unfold coeff
  rw [← integral_add_right_eq_self (μ := μcell) (fun x => UnitAddTorus.mFourier (-n) x * f (x-y)) y]
  simp only [add_sub_cancel_right, character_add]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  ring

private def diff (f : Cell → ℂ) (i : Fin 3) (t : ℝ) : Cell → ℂ :=
  (t:ℂ)⁻¹ • ((fun x => f (x-step i t))-f)

private theorem diff_mem {f : Cell → ℂ} (hf : MemLp f 2 μcell) (i : Fin 3) (t : ℝ) :
    MemLp (diff f i t) 2 μcell :=
  ((hf.comp_measurePreserving (mp_translate _)).sub hf).const_smul _

private theorem diff_coeff {f : Cell → ℂ} (hf : MemLp f 2 μcell) (i : Fin 3) (t : ℝ) (n : Modes) :
    coeff (diff f i t) n = multiplier (n i) t * coeff f n := by
  have htr : MemLp (fun x => f (x-step i t)) 2 μcell := hf.comp_measurePreserving (mp_translate _)
  let y := step i t
  rw [diff, coeff_smul (htr.sub hf), sub_eq_add_neg,
    show -f = (-1:ℂ) • f by simp, coeff_add htr (hf.const_smul _), coeff_smul hf,
    coeff_translate, character_step, multiplier]
  ring

private theorem diff_energy_bound {g : Cell → ℂ} (hg : MemH1 g) (i : Fin 3) (t : ℝ) :
    (∫ x, ‖diff g i t x‖^2 ∂μcell) ≤
    ∑' n : Modes, (1 + ∑ j, (n j : ℝ)^2) * ‖coeff g n‖^2 := by
  have hp := parseval (diff_mem hg.1 i t)
  rw [← hp.tsum_eq]
  apply hp.summable.tsum_le_tsum _ hg.2
  intro n
  rw [diff_coeff hg.1, norm_mul, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have h := pow_le_pow_left₀ (norm_nonneg _) (multiplier_le (n i) t) 2
  rw [Real.norm_eq_abs, sq_abs] at h
  have hs := Finset.single_le_sum (f := fun j => (n j : ℝ)^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  linarith

/-- Pointwise Lipschitz control of all translated differences transfers the cell Fourier H¹
condition; only L² membership of the target is needed separately. -/
theorem memH1_of_translation_bound {f g : Cell → ℂ} (hf : MemLp f 2 μcell)
    (hg : MemH1 g) {K : ℝ}
    (hl : ∀ y : Cell, ∀ᵐ x ∂μcell, ‖f (x-y)-f x‖ ≤ K * ‖g (x-y)-g x‖) : MemH1 f := by
  let E := ∑' n : Modes, (1 + ∑ j, (n j : ℝ)^2) * ‖coeff g n‖^2
  have hb (i : Fin 3) (t : ℝ) :
      (∫ x, ‖diff f i t x‖^2 ∂μcell) ≤ K^2*E := by
    calc
      _ ≤ ∫ x, K^2 * ‖diff g i t x‖^2 ∂μcell := by
        apply integral_mono_ae ((diff_mem hf i t).integrable_norm_pow (by decide))
          (((diff_mem hg.1 i t).integrable_norm_pow (by decide)).const_mul _)
        filter_upwards [hl (step i t)] with x hx
        rw [← mul_pow]
        apply pow_le_pow_left₀ (norm_nonneg _)
        simp only [diff, Pi.smul_apply, Pi.sub_apply, norm_smul]
        rw [mul_left_comm K]
        exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
      _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (diff_energy_bound hg i t) (sq_nonneg _)
  have hs (i : Fin 3) : Summable (fun n : Modes => (n i:ℝ)^2*‖coeff f n‖^2) := by
    apply summable_of_sum_le (c := K^2*E) (fun _ => by positivity)
    intro S
    have hbound (t : ℝ) : (∑ n ∈ S, ‖multiplier (n i) t‖^2 * ‖coeff f n‖^2) ≤ K^2*E := by
      have ht := parseval (diff_mem hf i t)
      refine le_trans ?_ (hb i t)
      rw [← ht.tsum_eq]
      have hpart := ht.summable.sum_le_tsum S (fun k _ => sq_nonneg ‖coeff (diff f i t) k‖)
      simpa only [diff_coeff hf, norm_mul, mul_pow] using hpart
    have hlim := tendsto_finsetSum S (fun n _ => ((tendsto_multiplier_norm (n i)).pow 2).mul_const (‖coeff f n‖^2))
    have h := le_of_tendsto' hlim hbound
    simpa only [Real.norm_eq_abs, sq_abs] using h
  refine ⟨hf, ?_⟩
  simpa only [Fin.sum_univ_three, add_mul, one_mul, add_assoc] using
    (((parseval hf).summable.add (hs 0)).add ((hs 1).add (hs 2)))

/-- A positive essential floor bounds the real field's reciprocal in the cell L∞ class. -/
theorem memLp_top_inv_of_floor {g : Cell → ℝ} (hg : MemH1 (fun x => (g x : ℂ)))
    {m : ℝ} (hm : 0 < m) (hfloor : ∀ᵐ x ∂μcell, m ≤ g x) :
    MemLp (fun x => (g x : ℂ)⁻¹) ∞ μcell := by
  let f : Cell → ℂ := fun x => (g x : ℂ)⁻¹
  have hmeas : AEStronglyMeasurable f μcell := hg.1.aestronglyMeasurable.aemeasurable.inv.aestronglyMeasurable
  apply memLp_top_of_bound hmeas (m⁻¹)
  filter_upwards [hfloor] with x hx
  simp only [f, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hm.trans_le hx)]
  exact inv_anti₀ hm hx

/-- The reciprocal of a positive real H¹ cell field is H¹ whenever the field has
a strictly positive essential lower bound. -/
theorem memH1_inv_of_floor {g : Cell → ℝ} (hg : MemH1 (fun x => (g x : ℂ)))
    {m : ℝ} (hm : 0 < m) (hfloor : ∀ᵐ x ∂μcell, m ≤ g x) :
    MemH1 (fun x => ((g x)⁻¹ : ℂ)) := by
  let f : Cell → ℂ := fun x => (g x : ℂ)⁻¹
  have hbounded : MemLp f ∞ μcell := memLp_top_inv_of_floor hg hm hfloor
  apply memH1_of_translation_bound (g := fun x => (g x : ℂ)) (K := (m^2)⁻¹)
    (hbounded.mono_exponent le_top) hg
  intro y
  filter_upwards [hfloor, (mp_translate y).quasiMeasurePreserving.ae hfloor] with x hx hy
  change m ≤ g (x-y) at hy
  have hpos := hm.trans_le hx
  have hpos' := hm.trans_le hy
  have hxy : (g (x-y))⁻¹ - (g x)⁻¹ = -(g (x-y)-g x) / (g (x-y)*g x) := by
    field_simp [hpos.ne', hpos'.ne']
    ring
  simp only [f, ← Complex.ofReal_inv, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [hxy, abs_div, abs_neg, abs_of_pos (mul_pos hpos' hpos), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right
    (inv_anti₀ (sq_pos_of_pos hm) (by simpa [pow_two] using mul_le_mul hy hx hm.le hpos'.le)) (abs_nonneg _)

end ThermalCrystals.Quotient
