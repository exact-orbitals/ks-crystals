import ThermalCrystals.GridWitnessKinetic
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Fourier H¹ estimates from translations

This supplies the elementary torus Sobolev calculus needed for square-root profiles,
without adding a hypothesis for the feasibility step itself.
-/

open MeasureTheory Filter Topology Complex
open scoped ENNReal InnerProductSpace ComplexConjugate

noncomputable section

namespace ThermalCrystals.GridMinimizer

def cellTranslate (h : Cell) (f : Cell → ℂ) (θ : Cell) : ℂ := f (h + θ)

theorem cell_add_preserving (h : Cell) :
    MeasurePreserving (fun θ : Cell => h + θ) μcell μcell := by
  unfold μcell
  exact measurePreserving_pi (fun _ : Fin 3 => AddCircle.haarAddCircle)
    (fun _ : Fin 3 => AddCircle.haarAddCircle)
    (fun a => measurePreserving_add_left AddCircle.haarAddCircle (h a))

theorem cellTranslate_memLp {f : Cell → ℂ} (hf : MemLp f 2 μcell) (h : Cell) :
    MemLp (cellTranslate h f) 2 μcell := hf.comp_measurePreserving (cell_add_preserving h)

theorem mFourier_point_add (n : Fin 3 → ℤ) (h θ : Cell) :
    UnitAddTorus.mFourier n (h + θ) =
      UnitAddTorus.mFourier n h * UnitAddTorus.mFourier n θ := by
  have hc (k : ℤ) (x y : UnitAddCircle) : fourier k (x + y) = fourier k x * fourier k y := by
    rw [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul,
      ← fourier_apply, ← fourier_apply]
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.add_apply, hc,
    Finset.prod_mul_distrib]

theorem coeff_cellTranslate (f : Cell → ℂ) (h : Cell) (n : Fin 3 → ℤ) :
    coeff (cellTranslate h f) n = UnitAddTorus.mFourier n h * coeff f n := by
  let F : Cell → ℂ := fun θ => UnitAddTorus.mFourier (-n) θ * f θ
  have hi : (∫ θ, F (h + θ) ∂μcell) = ∫ θ, F θ ∂μcell :=
    (cell_add_preserving h).integral_comp (MeasurableEquiv.addLeft h).measurableEmbedding F
  have hz : UnitAddTorus.mFourier n h * UnitAddTorus.mFourier (-n) h = 1 := by
    rw [UnitAddTorus.mFourier_neg, Complex.mul_conj]
    simp [Complex.normSq_eq_norm_sq, norm_mFourier_apply]
  calc
    _ = UnitAddTorus.mFourier n h * (∫ θ, F (h + θ) ∂μcell) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun θ => by
        change UnitAddTorus.mFourier (-n) θ * f (h + θ) =
          UnitAddTorus.mFourier n h *
            (UnitAddTorus.mFourier (-n) (h + θ) * f (h + θ))
        rw [mFourier_point_add]
        rw [← mul_assoc, ← mul_assoc, hz, one_mul]
    _ = _ := congrArg (fun z => UnitAddTorus.mFourier n h * z) hi

theorem coeff_sub_l2 {f g : Cell → ℂ} (hf : MemLp f 2 μcell) (hg : MemLp g 2 μcell)
    (n : Fin 3 → ℤ) : coeff (f - g) n = coeff f n - coeff g n := by
  have heq : f - g = f + (-1 : ℂ) • g := by funext θ; simp [sub_eq_add_neg]
  rw [heq, coeff_add hf (hg.const_smul (-1)), coeff_smul hg]
  ring

/-- Physical coordinates are not needed for this auxiliary reduced-coordinate shift. -/
def axisShift (a : Fin 3) (t : ℝ) : Cell := Pi.single a (t : UnitAddCircle)

theorem mFourier_axisShift (a : Fin 3) (n : Fin 3 → ℤ) (t : ℝ) :
    UnitAddTorus.mFourier n (axisShift a t) = fourier (n a) (t : UnitAddCircle) := by
  classical
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, axisShift]
  rw [Finset.prod_eq_single a]
  · simp
  · intro i _ hi
    simp [hi]
  · intro ha
    exact False.elim (ha (Finset.mem_univ a))

theorem axis_phase_bound (a : Fin 3) (n : Fin 3 → ℤ) (t : ℝ) :
    ‖UnitAddTorus.mFourier n (axisShift a t) - 1‖ ≤
      |2 * Real.pi * (n a : ℝ) * t| := by
  rw [mFourier_axisShift, fourier_coe_apply]
  norm_num only [Complex.ofReal_one, div_one]
  have heq : (2 * (Real.pi : ℂ) * Complex.I * (n a : ℂ) * (t : ℂ)) =
      Complex.I * ((2 * Real.pi * (n a : ℝ) * t : ℝ) : ℂ) := by push_cast; ring
  rw [heq]
  simpa only [Real.norm_eq_abs] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * (n a : ℝ) * t))

theorem axis_phase_quotient_limit (a : Fin 3) (n : Fin 3 → ℤ) :
    Tendsto (fun t : ℝ => ‖t⁻¹ • (UnitAddTorus.mFourier n (axisShift a t) - 1)‖ ^ 2)
      (𝓝[≠] 0) (𝓝 ((2 * Real.pi * (n a : ℝ)) ^ 2)) := by
  have hd : HasDerivAt (fun t : ℝ => fourier (n a) (t : UnitAddCircle))
      (Complex.I * ((2 * Real.pi * (n a : ℝ) : ℝ) : ℂ)) 0 := by
    convert hasDerivAt_fourier (1 : ℝ) (n a) 0 using 1
    simp only [AddCircle.coe_zero, fourier_eval_zero]
    push_cast
    ring
  have ht := hd.tendsto_slope_zero.norm.pow 2
  have hn : ‖Complex.I * ((2 * Real.pi * (n a : ℝ) : ℝ) : ℂ)‖ ^ 2 =
      (2 * Real.pi * (n a : ℝ)) ^ 2 := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hn] at ht
  simpa only [mFourier_axisShift, zero_add, AddCircle.coe_zero, fourier_eval_zero] using ht

theorem axis_difference_parseval {f : Cell → ℂ} (hf : MemLp f 2 μcell)
    (a : Fin 3) (t : ℝ) :
    HasSum (fun n : Fin 3 → ℤ =>
      ‖UnitAddTorus.mFourier n (axisShift a t) - 1‖ ^ 2 * ‖coeff f n‖ ^ 2)
      (∫ θ, ‖cellTranslate (axisShift a t) f θ - f θ‖ ^ 2 ∂μcell) := by
  have ht := cellTranslate_memLp hf (axisShift a t)
  convert parseval (ht.sub hf) using 1
  funext n
  rw [coeff_sub_l2 ht hf, coeff_cellTranslate]
  have heq : UnitAddTorus.mFourier n (axisShift a t) * coeff f n - coeff f n =
      (UnitAddTorus.mFourier n (axisShift a t) - 1) * coeff f n := by ring
  rw [heq, norm_mul, mul_pow]

theorem axis_summable {f : Cell → ℂ} (hf : MemH1 f) (a : Fin 3) :
    Summable (fun n : Fin 3 → ℤ => (n a : ℝ) ^ 2 * ‖coeff f n‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hf.2
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have h := Finset.single_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) =>
    sq_nonneg (n i : ℝ)) (Finset.mem_univ a)
  linarith

theorem axis_difference_bound {f : Cell → ℂ} (hf : MemH1 f) (a : Fin 3) (t : ℝ) :
    (∫ θ, ‖cellTranslate (axisShift a t) f θ - f θ‖ ^ 2 ∂μcell) ≤
      (2 * Real.pi * t) ^ 2 * (∑' n : Fin 3 → ℤ, (n a : ℝ) ^ 2 * ‖coeff f n‖ ^ 2) := by
  have hp := axis_difference_parseval hf.1 a t
  have hb (n : Fin 3 → ℤ) :
      ‖UnitAddTorus.mFourier n (axisShift a t) - 1‖ ^ 2 * ‖coeff f n‖ ^ 2 ≤
      (2 * Real.pi * t) ^ 2 * ((n a : ℝ) ^ 2 * ‖coeff f n‖ ^ 2) := by
    have h := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (axis_phase_bound a n t) 2) (sq_nonneg ‖coeff f n‖)
    simpa only [sq_abs, mul_pow, mul_assoc, mul_left_comm, mul_comm] using h
  rw [← hp.tsum_eq]
  simpa only [tsum_mul_left] using
    hp.summable.tsum_le_tsum hb ((axis_summable hf a).mul_left ((2 * Real.pi * t) ^ 2))

/-- A bounded family of reduced-coordinate L² difference quotients controls the
Fourier derivative series and entails H¹. -/
theorem memH1_of_axis_bounds {f : Cell → ℂ} (hf : MemLp f 2 μcell) (C : Fin 3 → ℝ)
    (_hC : ∀ a, 0 ≤ C a)
    (hbound : ∀ a t, t ≠ 0 →
      (∫ θ, ‖cellTranslate (axisShift a t) f θ - f θ‖ ^ 2 ∂μcell) ≤
        (2 * Real.pi * t) ^ 2 * C a) :
    MemH1 f ∧ ∀ a, (∑' n : Fin 3 → ℤ, (n a : ℝ) ^ 2 * ‖coeff f n‖ ^ 2) ≤ C a := by
  have hfin (a : Fin 3) (s : Finset (Fin 3 → ℤ)) :
      (∑ n ∈ s, (n a : ℝ) ^ 2 * ‖coeff f n‖ ^ 2) ≤ C a := by
    have ht : Tendsto (fun t : ℝ => ∑ n ∈ s,
        ‖t⁻¹ • (UnitAddTorus.mFourier n (axisShift a t) - 1)‖ ^ 2 * ‖coeff f n‖ ^ 2)
        (𝓝[≠] 0) (𝓝 (∑ n ∈ s, (2 * Real.pi * (n a : ℝ)) ^ 2 * ‖coeff f n‖ ^ 2)) :=
      tendsto_finsetSum s fun n _ => (axis_phase_quotient_limit a n).mul_const _
    have hb : (∑ n ∈ s, (2 * Real.pi * (n a : ℝ)) ^ 2 * ‖coeff f n‖ ^ 2) ≤
        (2 * Real.pi) ^ 2 * C a := by
      apply le_of_tendsto ht
      filter_upwards [self_mem_nhdsWithin] with t ht0
      have htne : t ≠ 0 := ht0
      have hp := axis_difference_parseval hf a t
      have hsum := hp.summable.sum_le_tsum s (fun n _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      rw [hp.tsum_eq] at hsum
      calc
        _ = (t⁻¹) ^ 2 * ∑ n ∈ s,
            ‖UnitAddTorus.mFourier n (axisShift a t) - 1‖ ^ 2 * ‖coeff f n‖ ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro n _
          rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
          ring
        _ ≤ (t⁻¹) ^ 2 * ((2 * Real.pi * t) ^ 2 * C a) :=
          mul_le_mul_of_nonneg_left (hsum.trans (hbound a t htne)) (sq_nonneg _)
        _ = _ := by field_simp
    have hpos : 0 < (2 * Real.pi) ^ 2 := by positivity
    apply (mul_le_mul_iff_right₀ hpos).mp
    convert hb using 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    ring
  have hs (a : Fin 3) := summable_of_sum_le (fun n => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hfin a)
  have hw : Summable (fun n : Fin 3 → ℤ =>
      (1 + ∑ a : Fin 3, (n a : ℝ) ^ 2) * ‖coeff f n‖ ^ 2) := by
    convert (parseval hf).summable.add (summable_sum (s := Finset.univ) (fun a _ => hs a)) using 1
    funext n
    rw [add_mul, one_mul, Finset.sum_mul]
  exact ⟨⟨hf, hw⟩, fun a => Real.tsum_le_of_sum_le
    (fun n => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hfin a)⟩

end ThermalCrystals.GridMinimizer
