import ThermalCrystals.Defs

/-! An arbitrarily small L² remainder and a bounded simple approximation give the
absolute quadratic form estimate used on the physical Bloch domain. -/
noncomputable section
open MeasureTheory Filter Set
open scoped NNReal ENNReal
namespace ThermalCrystals

private lemma holder_four_four_two : ENNReal.HolderTriple 4 4 2 := by
  constructor
  have h4 : ((4⁻¹ : ℝ≥0) : ℝ≥0∞) = (4 : ℝ≥0∞)⁻¹ :=
    ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0)
  rw [← h4, ← ENNReal.coe_inv_two, ← ENNReal.coe_add]
  congr 1
  norm_num

private theorem memLp_sq_norm_four {f : Cell → ℂ} (hf : MemLp f 4 μcell) :
    MemLp (fun x => ‖f x‖^2) 2 μcell := by
  let := holder_four_four_two
  simpa only [pow_two] using (hf.norm.fun_mul hf.norm : MemLp (fun x => ‖f x‖ * ‖f x‖) 2 μcell)

private theorem holder_abs_sq {v : Cell → ℝ} {f : Cell → ℂ}
    (hv : MemLp v 2 μcell) (hf : MemLp f 4 μcell) :
    (∫ x, |v x| * ‖f x‖^2 ∂μcell) ≤ lpNorm v 2 μcell * (lpNorm f 4 μcell)^2 := by
  have hs : MemLp (fun x => ‖f x‖^2) 2 μcell := memLp_sq_norm_four hf
  have hpq : Real.HolderConjugate 2 2 := Real.HolderConjugate.two_two
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (ae_of_all μcell fun x => abs_nonneg (v x)) (ae_of_all μcell fun x => sq_nonneg ‖f x‖)
    (by simpa using hv.norm : MemLp (fun x => |v x|) (ENNReal.ofReal 2) μcell)
    (by simpa using hs : MemLp (fun x => ‖f x‖^2) (ENNReal.ofReal 2) μcell)
  have e (x : Cell) : (‖f x‖^2)^2 = ‖f x‖^4 := by ring
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hv.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs]
  have powers (a : ℝ) (ha : 0 ≤ a) : (a ^ (4 : ℝ)⁻¹)^2 = a ^ (2 : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
    norm_num
  rw [powers _ (integral_nonneg fun x => by positivity)]
  simpa only [one_div, Real.rpow_ofNat, e] using h

/-- Every L² cell potential splits into a bounded part and an arbitrarily small multiplier
of the squared L⁴ norm. The constant is chosen before the orbital. -/
theorem l2_potential_epsilon {v : Cell → ℝ} (hv : MemLp v 2 μcell) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M ≥ (0:ℝ), ∀ {f : Cell → ℂ}, MemLp f 2 μcell → MemLp f 4 μcell →
      Integrable (fun x => |v x| * ‖f x‖^2) μcell ∧
      (∫ x, |v x| * ‖f x‖^2 ∂μcell) ≤ δ * (lpNorm f 4 μcell)^2 + M * (∫ x, ‖f x‖^2 ∂μcell) := by
  classical
  obtain ⟨g,hsmall,hg⟩ := hv.exists_simpleFunc_eLpNorm_sub_lt (by simp) (ENNReal.ofReal_ne_zero_iff.mpr hδ)
  let M := ∑ z ∈ g.range, |z|
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have bound (x : Cell) : |g x| ≤ M := Finset.single_le_sum (fun z _ => abs_nonneg z) (g.mem_range_self x)
  let u := v - (g : Cell → ℝ)
  have hu := hv.sub hg
  have small : lpNorm u 2 μcell ≤ δ := by
    rw [← toReal_eLpNorm, ← ENNReal.toReal_ofReal hδ.le]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hsmall.le
  refine ⟨M,hM,?_⟩
  intro f h2 h4
  have hsq : MemLp (fun x => ‖f x‖^2) 2 μcell := memLp_sq_norm_four h4
  have int (w : Cell → ℝ) (hw : MemLp w 2 μcell) : Integrable (fun x => |w x| * ‖f x‖^2) μcell := by
    simpa only [Real.norm_eq_abs] using memLp_one_iff_integrable.mp (hw.norm.fun_mul hsq)
  have mass := (memLp_two_iff_integrable_sq_norm h2.aestronglyMeasurable).mp h2
  refine ⟨int _ hv,?_⟩
  calc
    _ ≤ ∫ x, |u x| * ‖f x‖^2 + M * ‖f x‖^2 ∂μcell := by
      apply integral_mono (int _ hv) ((int _ hu).add (mass.const_mul _))
      intro x
      change |v x| * ‖f x‖^2 ≤ |u x| * ‖f x‖^2 + M * ‖f x‖^2
      rw [← add_mul]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      calc
        |v x| = |u x + g x| := by simp [u]
        _ ≤ |u x| + |g x| := abs_add_le _ _
        _ ≤ _ := add_le_add_right (bound x) _
    _ = (∫ x, |u x| * ‖f x‖^2 ∂μcell) + M * ∫ x, ‖f x‖^2 ∂μcell := by
      rw [integral_add (int _ hu) (mass.const_mul _), integral_const_mul]
    _ ≤ _ := add_le_add_left ((holder_abs_sq hu h4).trans
      (mul_le_mul_of_nonneg_right small (sq_nonneg _))) _

end ThermalCrystals
