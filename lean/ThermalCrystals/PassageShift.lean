import ThermalCrystals.CellSobolev
import ThermalCrystals.SubcriticalFormDomain
import ThermalCrystals.Uniqueness.Coercivity

/-! Common shifts for the reduced Bloch forms on a ball of real L² potentials.
Haar probability is built into `μcell`, and `kinForm` contains the physical 1/2.
Spin degeneracy enters only in the Fermi–Dirac occupations. -/
noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace ThermalCrystals.Passage

/-- Squared Fourier H¹ norm in reduced coordinates. -/
def cellEnergy (f : Cell → ℂ) : ℝ :=
  ∑' n : Fin 3 → ℤ, (1 + ∑ i, (n i : ℝ)^2) * ‖coeff f n‖^2

private theorem energy_nonneg (f : Cell → ℂ) : 0 ≤ cellEnergy f :=
  tsum_nonneg fun _ => by positivity

private theorem lpNorm_four_fourth {f : Cell → ℂ} (hf : MemLp f 4 μcell) :
    lpNorm f 4 μcell ^ 4 = ∫ x, ‖f x‖^4 ∂μcell := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ => by positivity)]
  norm_num

private theorem lpNorm_five_fifth {f : Cell → ℂ} (hf : MemLp f 5 μcell) :
    lpNorm f 5 μcell ^ 5 = ∫ x, ‖f x‖^5 ∂μcell := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ => by positivity)]
  norm_num

/-- Quantitative Ehrling estimate. The one fixed subcritical Sobolev exponent five suffices. -/
theorem lpNorm_four_sq_ehrling {K : ℝ} (hK : 0 < K)
    (h5 : ∀ f : Cell → ℂ, MemH1 f →
      MemLp f 5 μcell ∧ lpNorm f 5 μcell ≤ K * Real.sqrt (cellEnergy f))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ 0, ∀ f : Cell → ℂ, MemH1 f → lpNorm f 4 μcell ^ 2 ≤
      ε * cellEnergy f + C * (∫ x, ‖f x‖^2 ∂μcell) := by
  let t := K^5 / ε^2
  have ht : 0 < t := by dsimp [t]; positivity
  let C := t^2 / (2*ε)
  have hC : 0 < C := by dsimp [C]; positivity
  have hte : t * ε^2 = K^5 := div_mul_cancel₀ _ (by positivity)
  have hCe : C * (2*ε) = t^2 := div_mul_cancel₀ _ (by positivity)
  refine ⟨C,hC.le,fun f hf => ?_⟩
  let H := cellEnergy f
  let z := Real.sqrt H
  let M := ∫ x, ‖f x‖^2 ∂μcell
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have hz2 : z^2 = H := Real.sq_sqrt (energy_nonneg f)
  have hM : 0 ≤ M := integral_nonneg fun _ => sq_nonneg _
  obtain ⟨hf5,hf5b⟩ := h5 f hf
  have hf4 := memLp_four_of_memH1 hf
  have hi2 : Integrable (fun x => ‖f x‖^2) μcell := hf.1.integrable_norm_pow (p := 2) (by decide)
  have hi4 : Integrable (fun x => ‖f x‖^4) μcell := hf4.integrable_norm_pow (p := 4) (by decide)
  have hi5 : Integrable (fun x => ‖f x‖^5) μcell := hf5.integrable_norm_pow (p := 5) (by decide)
  by_cases hz0 : z = 0
  · obtain ⟨D,_,hD⟩ := fourier_h1_lpNorm_four
    have h := (hD f hf).2
    change lpNorm f 4 μcell ≤ D*z at h
    rw [hz0, mul_zero] at h
    have he := le_antisymm h lpNorm_nonneg
    change _ ≤ ε*H + C*M
    rw [he]
    simp only [zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true]
    exact add_nonneg (mul_nonneg hε.le (energy_nonneg _)) (mul_nonneg hC.le hM)
  have htz : 0 < t*z := mul_pos ht (lt_of_le_of_ne hz (Ne.symm hz0))
  have hpoint (x : Cell) : (t*z) * ‖f x‖^4 ≤ (t*z)^3 * ‖f x‖^2 + ‖f x‖^5 := by
    set a := ‖f x‖
    have ha : 0 ≤ a := norm_nonneg _
    by_cases hh : a ≤ t*z
    · have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hh 2)
          (show 0 ≤ (t*z)*a^2 by positivity)
      nlinarith only [h, show 0 ≤ a^5 by positivity]
    · nlinarith only [mul_le_mul_of_nonneg_right (le_of_not_ge hh) (show 0 ≤ a^4 by positivity),
          show 0 ≤ (t*z)^3*a^2 by positivity]
  have hi := integral_mono (hi4.const_mul (t*z)) ((hi2.const_mul ((t*z)^3)).add hi5) hpoint
  simp only [Pi.add_apply] at hi
  rw [integral_const_mul, integral_add (hi2.const_mul _) hi5, integral_const_mul,
      ← lpNorm_four_fourth hf4, ← lpNorm_five_fifth hf5] at hi
  change t*z*lpNorm f 4 μcell ^ 4 ≤ (t*z)^3*M + lpNorm f 5 μcell ^ 5 at hi
  have hp5 := pow_le_pow_left₀ lpNorm_nonneg hf5b 5
  change lpNorm f 5 μcell ^ 5 ≤ (K*z)^5 at hp5
  rw [mul_pow, ← hte] at hp5
  have h4 : lpNorm f 4 μcell ^ 4 ≤ (t*z)^2*M + ε^2*z^4 := by
    apply (mul_le_mul_iff_right₀ htz).mp
    nlinarith only [hi, hp5]
  change lpNorm f 4 μcell ^ 2 ≤ ε*H + C*M
  refine le_of_sq_le_sq ?_ (add_nonneg (mul_nonneg hε.le (energy_nonneg f)) (mul_nonneg hC.le hM))
  rw [← hz2]
  calc
    (lpNorm f 4 μcell ^ 2)^2 = lpNorm f 4 μcell ^ 4 := by ring
    _ ≤ _ := h4
    _ ≤ _ := by
      have he : (t*z)^2*M = C*(2*ε)*z^2*M := by rw [hCe]; ring
      rw [he]
      nlinarith only [sq_nonneg (C*M)]

/-- The absolute diagonal potential pairing has the sharp Hölder coefficient. -/
theorem absolute_potential_le {v : Cell → ℝ} {f : Cell → ℂ}
    (hv : MemLp v 2 μcell) (hf : MemH1 f) :
    (∫ x, |v x| * ‖f x‖^2 ∂μcell) ≤ lpNorm v 2 μcell * lpNorm f 4 μcell ^ 2 := by
  let : ENNReal.HolderTriple 4 4 2 := by
    constructor
    have h4 : ((4⁻¹ : ℝ≥0) : ℝ≥0∞) = (4 : ℝ≥0∞)⁻¹ := ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0)
    rw [← h4, ← ENNReal.coe_inv_two, ← ENNReal.coe_add]
    congr 1
    norm_num
  have h4 := memLp_four_of_memH1 hf
  have hs : MemLp (fun x => ‖f x‖ ^ 2) 2 μcell := by
    simpa only [pow_two] using h4.norm.fun_mul h4.norm
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μcell) (p := 2) (q := 2)
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩)
    (f := fun x => |v x|) (g := fun x => ‖f x‖^2)
    (Eventually.of_forall fun x => abs_nonneg _) (Eventually.of_forall fun x => sq_nonneg _)
    (by simpa [Real.norm_eq_abs] using hv.norm) (by simpa using hs)
  rw [lpNorm_eq_integral_norm_rpow_toReal (p := 2) (by norm_num) (by simp) hv.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, one_div, Real.norm_eq_abs] at h ⊢
  convert h using 2
  have he := congrArg Real.sqrt (lpNorm_four_fourth h4)
  rw [show lpNorm f 4 μcell ^ 4 = (lpNorm f 4 μcell ^ 2)^2 by ring,
    Real.sqrt_sq (sq_nonneg _), Real.sqrt_eq_rpow] at he
  simpa only [← pow_mul, show 2 * 2 = (4 : ℕ) by decide, one_div] using he

/-- One shift works on the entire potential ball, for every reduced
quasi-momentum, and for each potential selected on the same subsequence. -/
theorem l2_ball_shift_of_five {K : ℝ} (hK : 0 < K)
    (h5 : ∀ f : Cell → ℂ, MemH1 f →
      MemLp f 5 μcell ∧ lpNorm f 5 μcell ≤ K * Real.sqrt (cellEnergy f))
    (L : Lattice) {W : ℝ} (hW : 0 ≤ W) :
    ∃ S > (0 : ℝ), ∀ v : Cell → ℝ, MemLp v 2 μcell → lpNorm v 2 μcell ≤ W →
      ∀ κ ∈ BZ, ∀ f : Cell → ℂ, MemH1 f →
        kinCoercConst L / 2 * cellEnergy f + (inner2 f f).re ≤
          (form L v κ f f).re + S * (inner2 f f).re := by
  let c := kinCoercConst L
  have hc : 0 < c := kinCoercConst_pos L
  let ε := c / (2*(W+1))
  have hε : 0 < ε := div_pos hc (by positivity)
  have hsmall : W*ε ≤ c/2 := by
    have := div_mul_cancel₀ c (show 2*(W+1) ≠ 0 by positivity)
    change ε * (2*(W+1)) = c at this
    nlinarith
  obtain ⟨C,hC,hb⟩ := lpNorm_four_sq_ehrling hK h5 hε
  refine ⟨7*c+W*C+1,by positivity,fun v hv hvW κ hκ f hf => ?_⟩
  let M := ∫ x, ‖f x‖^2 ∂μcell
  have hKfree := Uniqueness.kinetic_h1_coercive L hκ hf
  change c * cellEnergy f ≤ (kinForm L κ f f).re + 7*c*M at hKfree
  have hdom := (formDom_iff_memH1_of_memLp_two hv).mpr hf
  obtain ⟨hi,hform⟩ := Uniqueness.form_self_re L v κ hv.aestronglyMeasurable hdom
  have hlow := integral_mono_ae hdom.2.neg hi (Eventually.of_forall fun x => by
    change -(|v x| * ‖f x‖^2) ≤ v x * ‖f x‖^2
    rw [← neg_mul]
    exact mul_le_mul_of_nonneg_right (neg_abs_le _) (sq_nonneg _))
  change (∫ x, -(|v x| * ‖f x‖^2) ∂μcell) ≤ _ at hlow
  rw [integral_neg] at hlow
  have hpot := (absolute_potential_le hv hf).trans
    ((mul_le_mul_of_nonneg_right hvW (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (hb f hf) hW))
  have hcoef := mul_le_mul_of_nonneg_right hsmall (energy_nonneg f)
  rw [Uniqueness.inner2_self_re hf.1,hform]
  change c / 2 * cellEnergy f + M ≤ _ + (7*c+W*C+1)*M
  change _ ≤ W*(ε*cellEnergy f + C*M) at hpot
  linarith

/-- Homogeneous form of the subcritical exponent-five embedding. -/
theorem cell_h1_five : ∃ K > (0 : ℝ), ∀ f : Cell → ℂ, MemH1 f →
    MemLp f 5 μcell ∧ lpNorm f 5 μcell ≤ K * Real.sqrt (cellEnergy f) := by
  obtain ⟨K,hK,h5⟩ := SubcriticalCell.uniform_eLpNorm_le_mul 5 (by norm_num) (by norm_num)
  refine ⟨K,hK, fun f hf => ?_⟩
  let z := Real.sqrt (cellEnergy f)
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have hz2 : z^2 = cellEnergy f := Real.sq_sqrt (energy_nonneg _)
  have hall (δ : ℝ) (hδ : 0 < δ) : eLpNorm f 5 μcell ≤ ENNReal.ofReal (K*(z+δ)) := by
    have he : cellEnergy f ≤ (z+δ)^2 := by rw [← hz2]; gcongr; linarith
    simpa using h5 (z+δ) (by positivity) f hf he
  have hmem : MemLp f 5 μcell := (hall 1 zero_lt_one).trans_lt ENNReal.ofReal_lt_top
  refine ⟨hmem, le_of_forall_pos_le_add fun ε hε => ?_⟩
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hall (ε/K) (by positivity))
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ K*(z+ε/K)), toReal_eLpNorm, mul_add,
    mul_div_cancel₀ _ hK.ne'] at this
  exact this

/-- A single common shift and a fixed lattice coercivity constant for every
potential in the L² ball and all reduced quasi-momenta. -/
theorem l2_ball_common_shift (L : Lattice) {W : ℝ} (hW : 0 ≤ W) :
    ∃ S > (0 : ℝ), ∀ v : Cell → ℝ, MemLp v 2 μcell → lpNorm v 2 μcell ≤ W →
      ∀ κ ∈ BZ, ∀ f : Cell → ℂ, MemH1 f →
        kinCoercConst L / 2 * cellEnergy f + (inner2 f f).re ≤
          (form L v κ f f).re + S * (inner2 f f).re := by
  obtain ⟨K,hK,h5⟩ := cell_h1_five
  exact l2_ball_shift_of_five hK h5 L hW

end ThermalCrystals.Passage
