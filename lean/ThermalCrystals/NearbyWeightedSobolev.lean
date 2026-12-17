import ThermalCrystals.CriticalCellSobolev
import ThermalCrystals.PassageLpShift
import ThermalCrystals.QuotientCovGradient

/-! Weighted Sobolev estimate on the normalized three-dimensional cell. -/

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.Nearby
open ThermalCrystals.Quotient

/-- The physical Γ-gradient energy density, including the mass term. -/
def gradientEnergy (L : Lattice) {f : Cell → ℂ} (hf : MemH1 f) (x : Cell) : ℝ :=
  (∑ i, ‖covGrad L 0 hf i x‖^2) + ‖f x‖^2

theorem gradientEnergy_nonneg (L : Lattice) {f : Cell → ℂ} (hf : MemH1 f) (x : Cell) :
    0 ≤ gradientEnergy L hf x := by unfold gradientEnergy; positivity

theorem gradientEnergy_integrable (L : Lattice) {f : Cell → ℂ} (hf : MemH1 f) :
    Integrable (gradientEnergy L hf) μcell :=
  (integrable_finsetSum _ fun i _ => (Lp.memLp (covGrad L 0 hf i)).integrable_norm_pow
      (p := 2) (by decide)).add (hf.1.integrable_norm_pow (p := 2) (by decide))

/-- An explicit conversion of the Fourier endpoint constant to the physical gradient. -/
def gradientSobolevConst (L : Lattice) : ℝ :=
  fourier_h1_lpNorm_six.choose ^ 2 * ((kinCoercConst L)⁻¹ + 7)

theorem gradientSobolevConst_pos (L : Lattice) : 0 < gradientSobolevConst L := by
  have := fourier_h1_lpNorm_six.choose_spec.1
  have := kinCoercConst_pos L
  unfold gradientSobolevConst
  positivity

theorem physicalGradient_sobolev (L : Lattice) {f : Cell → ℂ} (hf : MemH1 f) :
    MemLp f 6 μcell ∧ lpNorm f 6 μcell ^2 ≤
      gradientSobolevConst L * ∫ x, gradientEnergy L hf x ∂μcell := by
  let K := fourier_h1_lpNorm_six.choose
  obtain ⟨h6,hf6⟩ := fourier_h1_lpNorm_six.choose_spec.2 f hf
  refine ⟨h6,?_⟩
  let c := kinCoercConst L
  have hc : 0 < c := kinCoercConst_pos L
  let E := Passage.cellEnergy f
  let T := (kinForm L 0 f f).re
  let M := ∫ x, ‖f x‖^2 ∂μcell
  have hE : 0 ≤ E := tsum_nonneg fun _ => by positivity
  have hT : 0 ≤ T := (kinForm_self_nonneg L 0 hf).2
  have hM : 0 ≤ M := integral_nonneg fun _ => sq_nonneg _
  have h := Uniqueness.kinetic_h1_coercive L (κ := 0) (by simp [BZ,Set.mem_pi]) hf
  change c * E ≤ T + 7*c*M at h
  have h' : E ≤ c⁻¹*T+7*M := by
    apply (mul_le_mul_iff_right₀ hc).mp
    simpa [mul_add,← mul_assoc,hc.ne',mul_comm c 7] using h
  have hDi (i : Fin 3) := (Lp.memLp (covGrad L 0 hf i)).integrable_norm_pow (p := 2) (by decide)
  have hgrad : (∫ x, gradientEnergy L hf x ∂μcell) = 2*T+M := by
    unfold gradientEnergy T M
    rw [integral_add (integrable_finsetSum _ fun i _ => hDi i)
      (hf.1.integrable_norm_pow (p := 2) (by decide)),integral_finsetSum _ fun i _ => hDi i,
      kinForm_eq_covGrad L 0 hf hf]
    rw [show (1/2:ℂ) = ((1/2:ℝ):ℂ) from by norm_num,Complex.re_ofReal_mul,Complex.re_sum]
    simp_rw [Uniqueness.inner2_self_re (Lp.memLp _)]
    ring
  change lpNorm f 6 μcell ≤ K * Real.sqrt E at hf6
  rw [hgrad]
  calc
    _ ≤ (K*Real.sqrt E)^2 := pow_le_pow_left₀ lpNorm_nonneg hf6 2
    _ = K^2*E := by rw [mul_pow, Real.sq_sqrt hE]
    _ ≤ _ := by
      change K^2*E ≤ K^2*(c⁻¹+7)*(2*T+M)
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg K)
      nlinarith only [h',hT,mul_nonneg (inv_nonneg.mpr hc.le) hM,
        mul_nonneg (inv_nonneg.mpr hc.le) hT]

/-- Hölder controls the weighted 9/4 moment by the unweighted sixth norm. -/
theorem weighted_moment {g : Cell → ℝ} {f : Cell → ℂ} {W : ℝ} (hW : 0 ≤ W)
    (hg : eLpNorm (fun x => g x ^ 2) (ENNReal.ofReal (8/5:ℝ)) μcell ≤ ENNReal.ofReal W)
    (hf : MemLp f 6 μcell) :
    Integrable (fun x => g x ^ 2 * ‖f x‖^(9/4:ℝ)) μcell ∧
    (∫ x, g x ^ 2 * ‖f x‖^(9/4:ℝ) ∂μcell)^(8/9:ℝ) ≤
      W^(8/9:ℝ)*lpNorm f 6 μcell ^ 2 := by
  let w (x : Cell) := g x ^ 2
  let b (x : Cell) := ‖f x‖^(9/4:ℝ)
  have hb : eLpNorm b (ENNReal.ofReal (8/3:ℝ)) μcell =
      ENNReal.ofReal (lpNorm f 6 μcell ^ (9/4:ℝ)) := by
    dsimp only [b]
    rw [eLpNorm_norm_rpow f hf.aestronglyMeasurable (by norm_num : (0:ℝ)<9/4),
      ←ENNReal.ofReal_mul (by norm_num),←ENNReal.ofReal_rpow_of_nonneg lpNorm_nonneg (by norm_num),
      ofReal_lpNorm hf]
    norm_num
  have h : (8/5:ℝ).HolderConjugate (8/3) :=
    Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  let : ENNReal.HolderConjugate (ENNReal.ofReal (8/5:ℝ)) (ENNReal.ofReal (8/3:ℝ)) := h.ennrealOfReal
  have he : eLpNorm (w • b) 1 μcell ≤ ENNReal.ofReal (W*lpNorm f 6 μcell ^ (9/4:ℝ)) := by
    refine (eLpNorm_smul_le_mul_eLpNorm_of_pos (p := ENNReal.ofReal (8/5:ℝ))
      (q := ENNReal.ofReal (8/3:ℝ)) zero_lt_one).trans ((mul_le_mul' hg hb.le).trans_eq ?_)
    rw [ENNReal.ofReal_mul hW]
  have hi : Integrable (w • b) μcell := memLp_one_iff_integrable.mp (he.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨hi,?_⟩
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  rw [toReal_eLpNorm,lpNorm_one_eq_integral_norm hi.aestronglyMeasurable,
    ENNReal.toReal_ofReal (mul_nonneg hW (Real.rpow_nonneg lpNorm_nonneg _))] at hr
  change (∫ x, ‖g x ^ 2 * ‖f x‖^(9/4:ℝ)‖ ∂μcell) ≤ _ at hr
  simp_rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))] at hr
  have hh := Real.rpow_le_rpow (integral_nonneg fun x => mul_nonneg (sq_nonneg (g x))
    (Real.rpow_nonneg (norm_nonneg (f x)) (9/4))) hr (by norm_num : 0 ≤ (8/9:ℝ))
  rw [Real.mul_rpow hW (Real.rpow_nonneg lpNorm_nonneg _),
    ←Real.rpow_mul lpNorm_nonneg,show (9/4:ℝ)*(8/9)=2 by norm_num,Real.rpow_two] at hh
  exact hh

/-- The exponent is s=9/8. A positive lower bound d on the weight gives
constant W^(8/9) S_L / d when its L^(8/5) norm is at most W. The extended energy
on the right allows every real H¹ test, even when the weighted energy is infinite. -/
theorem weighted_sobolev (L : Lattice) {g z : Cell → ℝ} {d W : ℝ} (hd : 0 < d) (hW : 0 ≤ W)
    (hfloor : ∀ᵐ x ∂μcell, d ≤ g x ^ 2)
    (hweight : eLpNorm (fun x => g x ^ 2) (ENNReal.ofReal (8/5:ℝ)) μcell ≤ ENNReal.ofReal W)
    (hz : MemH1 (fun x => (z x : ℂ))) :
    Integrable (fun x => g x ^ 2 * |z x|^(9/4:ℝ)) μcell ∧
    ENNReal.ofReal ((∫ x, g x ^ 2 * |z x|^(9/4:ℝ) ∂μcell)^(8/9:ℝ)) ≤
      ENNReal.ofReal (W^(8/9:ℝ)*gradientSobolevConst L/d) *
        ∫⁻ x, ENNReal.ofReal (g x ^ 2 * gradientEnergy L hz x) ∂μcell := by
  obtain ⟨h6,hS⟩ := physicalGradient_sobolev L hz
  have hm := weighted_moment hW hweight h6
  simp only [Complex.norm_real,Real.norm_eq_abs] at hm
  refine ⟨hm.1,?_⟩
  let A := W^(8/9:ℝ)*gradientSobolevConst L
  have hA : 0 ≤ A := mul_nonneg (Real.rpow_nonneg hW _) (gradientSobolevConst_pos L).le
  have hu : (∫ x, g x ^ 2 * |z x|^(9/4:ℝ) ∂μcell)^(8/9:ℝ) ≤
      A/d * ∫ x, d * gradientEnergy L hz x ∂μcell := by
    rw [integral_const_mul, ←mul_assoc,div_mul_cancel₀ _ hd.ne']
    simpa only [A,mul_assoc] using hm.2.trans (mul_le_mul_of_nonneg_left hS (Real.rpow_nonneg hW _))
  have hcast := ENNReal.ofReal_le_ofReal hu
  rw [ENNReal.ofReal_mul (div_nonneg hA hd.le),ofReal_integral_eq_lintegral_ofReal
    ((gradientEnergy_integrable L hz).const_mul d) (ae_of_all _ fun x =>
      mul_nonneg hd.le (gradientEnergy_nonneg L hz x))] at hcast
  apply hcast.trans
  apply mul_le_mul_right
  apply lintegral_mono_ae
  filter_upwards [hfloor] with x hx
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hx (gradientEnergy_nonneg L hz x))

/-- The finite-energy version in ordinary real integrals, for weighted tests such as
truncations of the quotient. -/
theorem weighted_sobolev_of_integrable (L : Lattice) {g z : Cell → ℝ} {d W : ℝ}
    (hd : 0 < d) (hW : 0 ≤ W) (hfloor : ∀ᵐ x ∂μcell, d ≤ g x ^ 2)
    (hweight : eLpNorm (fun x => g x ^ 2) (ENNReal.ofReal (8/5:ℝ)) μcell ≤ ENNReal.ofReal W)
    (hz : MemH1 (fun x => (z x : ℂ)))
    (he : Integrable (fun x => g x ^ 2 * gradientEnergy L hz x) μcell) :
    (∫ x, g x ^ 2 * |z x|^(9/4:ℝ) ∂μcell)^(8/9:ℝ) ≤
      (W^(8/9:ℝ)*gradientSobolevConst L/d) *
        ∫ x, g x ^ 2 * gradientEnergy L hz x ∂μcell := by
  have h := (weighted_sobolev L hd hW hfloor hweight hz).2
  have hp := gradientSobolevConst_pos L
  have hc : 0 ≤ W^(8/9:ℝ)*gradientSobolevConst L/d := by positivity
  have hpos : 0 ≤ᵐ[μcell] (fun x => g x ^ 2 * gradientEnergy L hz x) :=
    ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (gradientEnergy_nonneg L hz x)
  rw [←ofReal_integral_eq_lintegral_ofReal he hpos,←ENNReal.ofReal_mul hc] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc (integral_nonneg_of_ae hpos))).mp h

/-- A qualitative essential upper bound on an individual weight supplies finite
energy. Its value does not enter the uniform Sobolev constant. -/
theorem weighted_gradientEnergy_integrable (L : Lattice) {f : Cell → ℂ} {g : Cell → ℝ}
    (hf : MemH1 f) (hg : MemLp (fun x => g x ^ 2) ∞ μcell) :
    Integrable (fun x => g x ^ 2 * gradientEnergy L hf x) μcell :=
  (gradientEnergy_integrable L hf).mul_of_top_right hg

end ThermalCrystals.Nearby
