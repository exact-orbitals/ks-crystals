module

public import ThermalCrystals.Ground.SelectedSpectatorWeight
public import ThermalCrystals.TraceForm

/-! # Translating one particle

A translation of one particle by a physical vector multiplies the Fourier coefficients by a
phase. The first difference is bounded by the gradient and the second difference by the
gradient of the first. Averaged over a radial density, the squared gradient of the first
difference bounds the second derivatives from below.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground

open Interacting SmoothMultiplier

variable {S : Lattice} {n : ℕ}

/-- The pairing of the momentum of a mode with a displacement. -/
def modeAngle (S : Lattice) (k : Fin 3 → ℤ) (h : Phys) : ℝ := ∑ d, S.momentum 0 k d * h d

theorem modeAngle_sq_le (S : Lattice) (k : Fin 3 → ℤ) (h : Phys) :
    modeAngle S k h ^ 2 ≤ ‖h‖ ^ 2 * ∑ d, S.momentum 0 k d ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, mul_comm]
  simp only [Real.norm_eq_abs, sq_abs]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun d => S.momentum 0 k d) fun d => h d

theorem modeAngle_neg (S : Lattice) (k : Fin 3 → ℤ) (h : Phys) :
    modeAngle S k (-h) = -modeAngle S k h := by
  simp [modeAngle]

/-- The translate of particle `i` by the physical vector `h`. -/
def tagTranslate (S : Lattice) (i : Fin n) (h : Phys) : SpaceSpinL2 S n →ₗᵢ[ℂ] SpaceSpinL2 S n :=
  sectorTranslate S (Pi.single i h)

theorem sectorCoeff_tagTranslate (i : Fin n) (h : Phys) (v : SpaceSpinL2 S n)
    (s : SectorSpin n) (k : SectorFreq n) :
    sectorCoeff S (tagTranslate S i h v) s k =
      Complex.exp (Complex.I * modeAngle S (k i) h) * sectorCoeff S v s k := by
  classical
  rw [tagTranslate, sectorCoeff_translate, sectorPhase, Finset.prod_eq_single i]
  · rw [Pi.single_eq_same]
    refine congrArg (· * _) ((Uniqueness.lift_mFourier_exp S (k i) h).trans (congrArg _ ?_))
    simp only [modeAngle, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, mul_assoc]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj]
    exact (Uniqueness.lift_mFourier_exp S (k j) 0).trans (by simp)
  · simp

theorem tagTranslate_neg_apply (i : Fin n) (h : Phys) (v : SpaceSpinL2 S n) :
    tagTranslate S i (-h) (tagTranslate S i h v) = v := by
  refine sector_ext_coeff S fun s k => ?_
  rw [sectorCoeff_tagTranslate, sectorCoeff_tagTranslate, modeAngle_neg, ← mul_assoc,
    ← Complex.exp_add]
  simp

theorem sectorCoeff_sub_tagTranslate (i : Fin n) (h : Phys) (v : SpaceSpinL2 S n)
    (s : SectorSpin n) (k : SectorFreq n) :
    sectorCoeff S (v - tagTranslate S i h v) s k =
      -(Complex.exp (Complex.I * modeAngle S (k i) h) - 1) * sectorCoeff S v s k := by
  have e : sectorCoeff S (v - tagTranslate S i h v) s k =
      sectorCoeff S v s k - sectorCoeff S (tagTranslate S i h v) s k := inner_sub_right ..
  rw [e, sectorCoeff_tagTranslate]
  ring

theorem sectorMemH2_tagTranslate (i : Fin n) (h : Phys) {v : SpaceSpinL2 S n}
    (hv : sectorMemH2 S v) : sectorMemH2 S (tagTranslate S i h v) := by
  intro s
  refine (hv s).congr fun k => ?_
  rw [sectorCoeff_tagTranslate, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
    one_mul]

theorem sectorKinOp_tagTranslate (i : Fin n) (h : Phys) {v : SpaceSpinL2 S n}
    (hv : sectorMemH2 S v) :
    sectorKinOp S (tagTranslate S i h v) (sectorMemH2_tagTranslate i h hv) =
      tagTranslate S i h (sectorKinOp S v hv) := by
  refine sector_ext_coeff S fun s k => ?_
  rw [sectorCoeff_kinOp, sectorCoeff_tagTranslate, sectorCoeff_tagTranslate, sectorCoeff_kinOp]
  ring

/-- The kinetic operator is additive on its domain. -/
theorem sectorKinOp_sub {u v : SpaceSpinL2 S n} (hu : sectorMemH2 S u) (hv : sectorMemH2 S v) :
    ∃ h : sectorMemH2 S (u - v),
      sectorKinOp S (u - v) h = sectorKinOp S u hu - sectorKinOp S v hv := by
  refine graph_of_coeff S _ _ fun s k => ?_
  have e (a b : SpaceSpinL2 S n) :
      sectorCoeff S (a - b) s k = sectorCoeff S a s k - sectorCoeff S b s k := inner_sub_right ..
  rw [e, e, sectorCoeff_kinOp, sectorCoeff_kinOp, mul_sub]

/-- A vector with weak derivatives in the coordinates of particle `i` changes under a
translation of that particle by at most the length times the gradient. -/
theorem norm_sub_tagTranslate_sq_le (i : Fin n) (h : Phys) {v : SpaceSpinL2 S n}
    {g : Fin 3 → SpaceSpinL2 S n}
    (hg : ∀ d s k, sectorCoeff S (g d) s k = sectorGradFactor S i d k * sectorCoeff S v s k) :
    ‖v - tagTranslate S i h v‖ ^ 2 ≤ ‖h‖ ^ 2 * ∑ d, ‖g d‖ ^ 2 := by
  refine hasSum_le (fun a => ?_) (hasSum_norm_sectorCoeff_sq _ _)
    ((hasSum_sum (s := Finset.univ) fun d _ => hasSum_norm_sectorCoeff_sq _ (g d)).mul_left (‖h‖ ^ 2))
  have h₁ := pow_le_pow_left₀ (norm_nonneg _)
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := modeAngle S (a.2 i) h)) 2
  have h₂ := h₁.trans_eq (by rw [Real.norm_eq_abs, sq_abs])
  have h₃ (d : Fin 3) : ‖sectorCoeff S (g d) a.1 a.2‖ ^ 2 =
      S.momentum 0 (a.2 i) d ^ 2 * ‖sectorCoeff S v a.1 a.2‖ ^ 2 := by
    rw [hg, sectorGradFactor, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      mul_pow, Real.norm_eq_abs, sq_abs]
  rw [sectorCoeff_sub_tagTranslate, norm_mul, norm_neg, mul_pow]
  simp only [h₃, ← Finset.sum_mul]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h₂.trans (modeAngle_sq_le S _ h)) (sq_nonneg _)

/-- The squared gradient of particle `i` in Fourier coefficients. -/
theorem hasSum_tagGradient_sq (i : Fin n) {v : SpaceSpinL2 S n} (hv : sectorMemH1 S v) :
    HasSum (fun a : SectorSpin n × SectorFreq n =>
      (2 * S.kin 0 (a.2 i)) * ‖sectorCoeff S v a.1 a.2‖ ^ 2)
      (∑ d, ‖hardySectorGradient S v i d‖ ^ 2) := by
  refine (hasSum_sum (s := Finset.univ) fun d _ =>
    hasSum_norm_sectorCoeff_sq S (hardySectorGradient S v i d)).congr_fun fun a => ?_
  have e (d : Fin 3) : ‖sectorCoeff S (hardySectorGradient S v i d) a.1 a.2‖ ^ 2 =
      S.momentum 0 (a.2 i) d ^ 2 * ‖sectorCoeff S v a.1 a.2‖ ^ 2 := by
    rw [sectorCoeff_hardySectorGradient S v hv, sectorGradFactor, norm_mul, norm_mul,
      Complex.norm_I, one_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
  simp only [e, ← Finset.sum_mul, Lattice.kin]
  ring

/-- The squared gradient of a first difference bounds a finite part of the second
derivatives from below. -/
theorem sum_angle_sq_le_gradient_difference (i : Fin n) (h : Phys) {v : SpaceSpinL2 S n}
    (hv : sectorMemH2 S v) (A : Finset (SectorSpin n × SectorFreq n))
    (hA : ∀ a ∈ A, |modeAngle S (a.2 i) h| ≤ Real.pi) :
    ∑ a ∈ A, (2 / Real.pi) ^ 2 * modeAngle S (a.2 i) h ^ 2 *
        ((2 * S.kin 0 (a.2 i)) * ‖sectorCoeff S v a.1 a.2‖ ^ 2) ≤
      ∑ d, ‖hardySectorGradient S (v - tagTranslate S i h v) i d‖ ^ 2 := by
  obtain ⟨hD, -⟩ := sectorKinOp_sub hv (sectorMemH2_tagTranslate i h hv)
  have kin (a : SectorSpin n × SectorFreq n) : 0 ≤ 2 * S.kin 0 (a.2 i) :=
    mul_nonneg zero_le_two (kin_nonneg S 0 _)
  refine (Finset.sum_le_sum fun a ha => ?_).trans
    (sum_le_hasSum A (fun a _ => mul_nonneg (kin a) (sq_nonneg _))
      (hasSum_tagGradient_sq i hD.memH1))
  have low : (2 / Real.pi) ^ 2 * modeAngle S (a.2 i) h ^ 2 ≤
      ‖Complex.exp (Complex.I * modeAngle S (a.2 i) h) - 1‖ ^ 2 := by
    set x := modeAngle S (a.2 i) h
    have hx := Real.mul_le_sin (x := |x| / 2) (by positivity) (by linarith [hA a ha])
    have hs : Real.sin (|x| / 2) ≤ |Real.sin (x / 2)| := by
      rcases abs_choice x with e | e
      · rw [e]
        exact le_abs_self _
      · rw [e, neg_div, Real.sin_neg]
        exact neg_le_abs _
    rw [← mul_pow, ← sq_abs (2 / Real.pi * x), abs_mul, abs_of_pos (div_pos two_pos Real.pi_pos)]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_two]
    linarith
  rw [sectorCoeff_sub_tagTranslate, norm_mul, norm_neg, mul_pow, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right low (sq_nonneg _)) (kin a)

end ThermalCrystals.Ground
