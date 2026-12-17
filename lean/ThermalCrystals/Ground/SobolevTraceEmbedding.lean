import ThermalCrystals.Ground.SobolevTraceFourier
import ThermalCrystals.Ground.CriticalFourierSobolev

/-!
# Sobolev embeddings of Hilbert-valued jets

For a complex Hilbert space `H` whose real structure is the restriction of the complex one, and
a jet `J` of order `p` on `ℝⁿ` (`IsHilbertSobolevJet p J`), this file proves:

* A1 `jet_embedding` (`n < 2p`): `hilbertRep (J [])` is continuous, equals `J []` almost
  everywhere, and `‖hilbertRep (J []) x‖² ≤ C (Rⁿ E₀ + E_p / R^{2p-n})` for every `R > 0`, where
  `E_k = hardyJetIntegral J k []`.
* `jet_represents` (dimension `m + 1`, `m + 1 < 2p`): the representative represents
  `l2Distribution (J [])` in the sense of TN's `CriticalFourier.Represents`.
* C4 `jet_two_norm` (`n < 2p`): if `fK = ι ∘ JQ []` almost everywhere for a bounded real-linear
  `ι`, then `hilbertRep fK = ι ∘ hilbertRep (JQ [])` everywhere.
* A2 `jet_holder` (`2p = n + 1`): `‖rep x - rep y‖² ≤ C ‖x - y‖ E_p`.

The representative is the inverse Fourier transform of `l2Fourier (J [])`
(`sobolevEmbed_hilbertRep_eq_fourierInv`), which is integrable for `n < 2p` by a weighted
Cauchy–Schwarz bound with the weight `(1 + ‖ξ / R‖²)^p` and the Plancherel identities of `SobolevTraceFourier`.
`sobolevEmbed_apply_eq_integral` generalizes TN's private `inverse_represents` from the critical
weight to any tempered distribution whose Fourier transform is an integrable `L²` class, in every
dimension. The Hölder bound uses `‖e^{ia} - e^{ib}‖ ≤ min 2 |a - b|` and the kernel
`∫ min ((h ‖ξ‖)², 1) / ‖ξ‖^{n+1} dξ = h ∫ min (‖ξ‖², 1) / ‖ξ‖^{n+1} dξ`, computed in polar
coordinates as in TN's `CriticalFourierKernel`.

A3 (`C¹` and Taylor at `2p = n + 3`) is not in this file.
-/

noncomputable section
open MeasureTheory Filter Topology FourierTransform TemperedDistribution Set
open scoped ContDiff FourierTransform SchwartzMap LineDeriv ENNReal

universe u v

namespace ThermalCrystals.Ground

local notation:max "Euc" n:max => EuclideanSpace ℝ (Fin n)

/-! ## The weighted Cauchy–Schwarz bound for the `L¹` norm -/

section Weighted

/-- The constant of the subcritical `L¹` bound: `2^p ∫ (1 + ‖η‖²)^{-p} dη`. -/
private def weightConstant (n p : ℕ) : ℝ :=
  2 ^ p * ∫ η : Euc n, (1 + ‖η‖ ^ 2) ^ (-(2 * (p : ℝ)) / 2) ∂(volume : Measure (Euc n))

private theorem weightConstant_nonneg (n p : ℕ) : 0 ≤ weightConstant n p :=
  mul_nonneg (by positivity) (integral_nonneg fun _ => Real.rpow_nonneg (by positivity) _)

private theorem one_add_pow_le (t : ℝ) (ht : 0 ≤ t) (p : ℕ) :
    (1 + t) ^ p ≤ 2 ^ p * (1 + t ^ p) := by
  rcases le_total t 1 with h | h
  · calc (1 + t) ^ p ≤ 2 ^ p := pow_le_pow_left₀ (by positivity) (by linarith) p
      _ ≤ 2 ^ p * (1 + t ^ p) :=
        le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg ht p])
  · calc (1 + t) ^ p ≤ (2 * t) ^ p := pow_le_pow_left₀ (by positivity) (by linarith) p
      _ = 2 ^ p * t ^ p := mul_pow _ _ _
      _ ≤ 2 ^ p * (1 + t ^ p) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- For `n < 2p`, a function with `‖g‖²` and `‖ξ‖^{2p} ‖g‖²` integrable is integrable, and
`(∫ ‖g‖)² ≤ C (Rⁿ ∫ ‖g‖² + ∫ ‖ξ‖^{2p} ‖g‖² / R^{2p-n})` for every `R > 0`. -/
private theorem integral_norm_sq_le {E : Type*} [NormedAddCommGroup E] {n p : ℕ}
    (hnp : n < 2 * p) {g : Euc n → E} (hg : AEStronglyMeasurable g (volume : Measure (Euc n)))
    (h0 : Integrable (fun ξ => ‖g ξ‖ ^ 2) (volume : Measure (Euc n)))
    (hp : Integrable (fun ξ => ‖ξ‖ ^ (2 * p) * ‖g ξ‖ ^ 2) (volume : Measure (Euc n)))
    {R : ℝ} (hR : 0 < R) :
    Integrable g (volume : Measure (Euc n)) ∧
    (∫ ξ, ‖g ξ‖ ∂(volume : Measure (Euc n))) ^ 2 ≤ weightConstant n p *
      (R ^ n * ∫ ξ, ‖g ξ‖ ^ 2 ∂(volume : Measure (Euc n)) +
        (∫ ξ, ‖ξ‖ ^ (2 * p) * ‖g ξ‖ ^ 2 ∂(volume : Measure (Euc n))) / R ^ (2 * p - n)) := by
  set s : Euc n → ℝ := fun ξ => 1 + ‖R⁻¹ • ξ‖ ^ 2 with hs
  have hs0 : ∀ ξ, 0 < s ξ := fun ξ => by positivity
  have hsm : Measurable s := by fun_prop
  set a : Euc n → ℝ := fun ξ => s ξ ^ (-(p : ℝ) / 2) with ha
  set b : Euc n → ℝ := fun ξ => s ξ ^ ((p : ℝ) / 2) * ‖g ξ‖ with hb
  have hab : ∀ ξ, a ξ * b ξ = ‖g ξ‖ := fun ξ => by
    simp only [ha, hb]
    rw [← mul_assoc, ← Real.rpow_add (hs0 ξ), neg_div, neg_add_cancel, Real.rpow_zero, one_mul]
  have ha2 : ∀ ξ, a ξ ^ 2 = (1 + ‖R⁻¹ • ξ‖ ^ 2) ^ (-(2 * (p : ℝ)) / 2) := fun ξ => by
    simp only [ha]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hs0 ξ).le]
    congr 1
    push_cast
    ring
  have hb2 : ∀ ξ, b ξ ^ 2 = s ξ ^ p * ‖g ξ‖ ^ 2 := fun ξ => by
    simp only [hb]
    rw [mul_pow, ← Real.rpow_natCast (s ξ ^ ((p : ℝ) / 2)), ← Real.rpow_mul (hs0 ξ).le,
      ← Real.rpow_natCast (s ξ) p]
    congr 2
    push_cast
    ring
  have hb2le : ∀ ξ, b ξ ^ 2 ≤
      2 ^ p * (‖g ξ‖ ^ 2 + (R ^ (2 * p))⁻¹ * (‖ξ‖ ^ (2 * p) * ‖g ξ‖ ^ 2)) := fun ξ => by
    rw [hb2]
    have ht : ‖R⁻¹ • ξ‖ ^ 2 = (R ^ 2)⁻¹ * ‖ξ‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR, mul_pow, inv_pow]
    calc s ξ ^ p * ‖g ξ‖ ^ 2 ≤ 2 ^ p * (1 + (‖R⁻¹ • ξ‖ ^ 2) ^ p) * ‖g ξ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (one_add_pow_le _ (sq_nonneg _) p) (sq_nonneg _)
      _ = _ := by
        rw [ht, mul_pow, inv_pow, ← pow_mul, ← pow_mul]
        ring
  have hfin : ((Module.finrank ℝ (Euc n) : ℕ) : ℝ) < 2 * (p : ℝ) := by
    rw [finrank_euclideanSpace_fin]
    exact_mod_cast hnp
  have hI := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure (Euc n))) hfin
  have ham : Measurable a := hsm.pow_const _
  have hbm : AEStronglyMeasurable b (volume : Measure (Euc n)) :=
    (hsm.pow_const _).aestronglyMeasurable.mul hg.norm
  have ha2i : Integrable (fun ξ => a ξ ^ 2) (volume : Measure (Euc n)) := by
    simp_rw [ha2]
    exact hI.comp_smul (inv_ne_zero hR.ne')
  have ha2int : ∫ ξ, a ξ ^ 2 ∂(volume : Measure (Euc n)) =
      R ^ n * ∫ η : Euc n, (1 + ‖η‖ ^ 2) ^ (-(2 * (p : ℝ)) / 2) ∂(volume : Measure (Euc n)) := by
    simp_rw [ha2]
    rw [Measure.integral_comp_inv_smul_of_nonneg volume
      (fun η : Euc n => (1 + ‖η‖ ^ 2) ^ (-(2 * (p : ℝ)) / 2)) hR.le, finrank_euclideanSpace_fin,
      smul_eq_mul]
  have hdom : Integrable (fun ξ => 2 ^ p * (‖g ξ‖ ^ 2 + (R ^ (2 * p))⁻¹ *
      (‖ξ‖ ^ (2 * p) * ‖g ξ‖ ^ 2))) (volume : Measure (Euc n)) :=
    (h0.add (hp.const_mul _)).const_mul _
  have hb2i : Integrable (fun ξ => b ξ ^ 2) (volume : Measure (Euc n)) :=
    hdom.mono' (hbm.pow 2) (ae_of_all _ fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hb2le ξ)
  have hb2int : ∫ ξ, b ξ ^ 2 ∂(volume : Measure (Euc n)) ≤
      2 ^ p * (∫ ξ, ‖g ξ‖ ^ 2 ∂(volume : Measure (Euc n)) + (R ^ (2 * p))⁻¹ *
        ∫ ξ, ‖ξ‖ ^ (2 * p) * ‖g ξ‖ ^ 2 ∂(volume : Measure (Euc n))) := by
    refine (integral_mono hb2i hdom hb2le).trans_eq ?_
    rw [integral_const_mul, integral_add h0 (hp.const_mul _), integral_const_mul]
  have haL : MemLp a 2 (volume : Measure (Euc n)) :=
    (memLp_two_iff_integrable_sq ham.aestronglyMeasurable).2 ha2i
  have hbL : MemLp b 2 (volume : Measure (Euc n)) :=
    (memLp_two_iff_integrable_sq hbm).2 hb2i
  refine ⟨?_, ?_⟩
  · refine ((ha2i.add hb2i).div_const 2).mono' hg (ae_of_all _ fun ξ => ?_)
    rw [Pi.add_apply, ← hab ξ]
    nlinarith [sq_nonneg (a ξ - b ξ)]
  · have cs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := (volume : Measure (Euc n)))
      (p := (2 : ℝ)) (q := (2 : ℝ)) (by norm_num [Real.holderConjugate_iff])
      (ae_of_all _ fun ξ => Real.rpow_nonneg (hs0 ξ).le _)
      (ae_of_all _ fun ξ => mul_nonneg (Real.rpow_nonneg (hs0 ξ).le _) (norm_nonneg _))
      (by simpa using haL) (by simpa using hbL)
    simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at cs
    rw [show (∫ ξ, a ξ * b ξ ∂(volume : Measure (Euc n))) = ∫ ξ, ‖g ξ‖ ∂(volume : Measure (Euc n))
      from integral_congr_ae (ae_of_all _ hab)] at cs
    have hA : 0 ≤ ∫ ξ, a ξ ^ 2 ∂(volume : Measure (Euc n)) := integral_nonneg fun _ => sq_nonneg _
    have hB : 0 ≤ ∫ ξ, b ξ ^ 2 ∂(volume : Measure (Euc n)) := integral_nonneg fun _ => sq_nonneg _
    have hsq := pow_le_pow_left₀ (integral_nonneg fun ξ => norm_nonneg (g ξ)) cs 2
    rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB, ha2int] at hsq
    refine hsq.trans ?_
    have hpow : R ^ (2 * p) = R ^ (2 * p - n) * R ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hnp.le]
    have hRn : 0 < R ^ n := pow_pos hR n
    have hRm : 0 < R ^ (2 * p - n) := pow_pos hR _
    have hI0 : 0 ≤ ∫ η : Euc n, (1 + ‖η‖ ^ 2) ^ (-(2 * (p : ℝ)) / 2) ∂(volume : Measure (Euc n)) :=
      integral_nonneg fun _ => Real.rpow_nonneg (by positivity) _
    calc R ^ n * (∫ η : Euc n, (1 + ‖η‖ ^ 2) ^ (-(2 * (p : ℝ)) / 2) ∂(volume : Measure (Euc n))) *
          ∫ ξ, b ξ ^ 2 ∂(volume : Measure (Euc n))
        ≤ R ^ n * (∫ η : Euc n, (1 + ‖η‖ ^ 2) ^ (-(2 * (p : ℝ)) / 2)
            ∂(volume : Measure (Euc n))) *
          (2 ^ p * (∫ ξ, ‖g ξ‖ ^ 2 ∂(volume : Measure (Euc n)) + (R ^ (2 * p))⁻¹ *
            ∫ ξ, ‖ξ‖ ^ (2 * p) * ‖g ξ‖ ^ 2 ∂(volume : Measure (Euc n)))) :=
          mul_le_mul_of_nonneg_left hb2int (mul_nonneg hRn.le hI0)
      _ = _ := by
        rw [hpow, weightConstant]
        field_simp

end Weighted

/-! ## The Hölder kernel in dimension `N + 1` -/

section Kernel

/-- The radial profile `min (s², 1) / s^{N+2}` of the Hölder kernel in dimension `N + 1`. -/
private def holderProfile (N : ℕ) (s : ℝ) : ℝ := min (s ^ 2) 1 / s ^ (N + 2)

/-- The Hölder kernel `min ((r ‖ξ‖)², 1) / ‖ξ‖^{N+2}` at scale `r` in dimension `N + 1`. -/
private def holderKernel (N : ℕ) (r : ℝ) (ξ : Euc (N + 1)) : ℝ :=
  min ((r * ‖ξ‖) ^ 2) 1 / ‖ξ‖ ^ (N + 2)

private theorem holderKernel_nonneg (N : ℕ) (r : ℝ) (ξ : Euc (N + 1)) : 0 ≤ holderKernel N r ξ :=
  div_nonneg (le_min (by positivity) zero_le_one) (by positivity)

private theorem holderProfile_integrable (N : ℕ) :
    Integrable (fun ξ : Euc (N + 1) => holderProfile N ‖ξ‖) (volume : Measure (Euc (N + 1))) := by
  rw [integrable_fun_norm_addHaar volume]
  simp only [finrank_euclideanSpace_fin, Nat.add_sub_cancel]
  let g (s : ℝ) := s ^ N • holderProfile N s
  have low : IntegrableOn g (Ioc 0 1) := by
    apply (integrableOn_const (C := (1 : ℝ)) (μ := volume) (s := Ioc (0 : ℝ) 1)
      (by simp)).congr_fun _ measurableSet_Ioc
    intro s hs
    have hp := hs.1
    have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ hp.le hs.2
    change 1 = s ^ N * (min (s ^ 2) 1 / s ^ (N + 2))
    rw [min_eq_left hs2, pow_add]
    field_simp
  have high : IntegrableOn g (Ioi 1) := by
    have ih := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)
    apply ih.congr_fun _ measurableSet_Ioi
    intro s hs
    have hp : 0 < s := by linarith [mem_Ioi.mp hs]
    have hs2 : 1 ≤ s ^ 2 := one_le_pow₀ (mem_Ioi.mp hs).le
    change s ^ (-2 : ℝ) = s ^ N * (min (s ^ 2) 1 / s ^ (N + 2))
    rw [min_eq_right hs2, pow_add, show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hp.le]
    simp only [Real.rpow_natCast]
    field_simp
  exact (low.union high).mono_set (Ioi_subset_Ioc_union_Ioi (a := 0) (b := 1))

private theorem holderKernel_scale {N : ℕ} {r : ℝ} (hr : 0 < r) (ξ : Euc (N + 1)) :
    holderKernel N r ξ = r ^ (N + 2) * holderProfile N ‖r • ξ‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  unfold holderKernel holderProfile
  rw [mul_pow r ‖ξ‖ (N + 2), mul_comm (r ^ (N + 2)) (‖ξ‖ ^ (N + 2)), mul_div_assoc',
    mul_comm (r ^ (N + 2)), mul_div_mul_right _ _ (pow_ne_zero _ hr.ne')]

/-- The Hölder kernel is integrable, and its integral at scale `r` is `r` times its integral at
scale `1`. -/
private theorem holderKernel_integral (N : ℕ) {r : ℝ} (hr : 0 < r) :
    Integrable (holderKernel N r) (volume : Measure (Euc (N + 1))) ∧
    ∫ ξ, holderKernel N r ξ ∂(volume : Measure (Euc (N + 1))) =
      r * ∫ ξ, holderKernel N 1 ξ ∂(volume : Measure (Euc (N + 1))) := by
  have unit (ξ : Euc (N + 1)) : holderKernel N 1 ξ = holderProfile N ‖ξ‖ := by
    simp only [holderKernel, holderProfile, one_mul]
  have hi : Integrable (fun ξ : Euc (N + 1) => holderProfile N ‖r • ξ‖) volume :=
    (holderProfile_integrable N).comp_smul hr.ne'
  have changeVar := Measure.integral_comp_smul_of_nonneg volume
    (fun ξ : Euc (N + 1) => holderProfile N ‖ξ‖) r (hR := hr.le)
  simp only [finrank_euclideanSpace_fin, smul_eq_mul] at changeVar
  constructor
  · exact (hi.const_mul (r ^ (N + 2))).congr (.of_forall fun ξ => (holderKernel_scale hr ξ).symm)
  · calc ∫ ξ, holderKernel N r ξ ∂(volume : Measure (Euc (N + 1)))
        = ∫ ξ : Euc (N + 1), r ^ (N + 2) * holderProfile N ‖r • ξ‖ :=
          integral_congr_ae (.of_forall (holderKernel_scale hr))
      _ = r ^ (N + 2) * ((r ^ (N + 1))⁻¹ * ∫ ξ : Euc (N + 1), holderProfile N ‖ξ‖) := by
          rw [integral_const_mul, changeVar]
      _ = r * ∫ ξ : Euc (N + 1), holderProfile N ‖ξ‖ := by
          rw [pow_succ r (N + 1)]
          field_simp
      _ = r * ∫ ξ : Euc (N + 1), holderKernel N 1 ξ := by simp_rw [unit]

/-- For `2p = N + 2` (dimension `N + 1`) and `h > 0`:
`(∫ min 2 (2π h ‖ξ‖) ‖g ξ‖)² ≤ 4π² κ h ∫ ‖ξ‖^{2p} ‖g ξ‖²`, with `κ` the unit Hölder kernel
integral. -/
private theorem holder_integral_sq_le {E : Type*} [NormedAddCommGroup E] {N p : ℕ}
    (hpN : 2 * p = N + 2) {g : Euc (N + 1) → E}
    (hg : AEStronglyMeasurable g (volume : Measure (Euc (N + 1))))
    (hp : Integrable (fun ξ => ‖ξ‖ ^ (2 * p) * ‖g ξ‖ ^ 2) (volume : Measure (Euc (N + 1))))
    {h : ℝ} (hh : 0 < h) :
    (∫ ξ, min 2 (2 * Real.pi * h * ‖ξ‖) * ‖g ξ‖ ∂(volume : Measure (Euc (N + 1)))) ^ 2 ≤
      4 * Real.pi ^ 2 * (∫ ξ, holderKernel N 1 ξ ∂(volume : Measure (Euc (N + 1)))) * h *
        ∫ ξ, ‖ξ‖ ^ (2 * p) * ‖g ξ‖ ^ 2 ∂(volume : Measure (Euc (N + 1))) := by
  set m : Euc (N + 1) → ℝ := fun ξ => min 2 (2 * Real.pi * h * ‖ξ‖) with hm
  set k : Euc (N + 1) → ℝ := fun ξ => m ξ / ‖ξ‖ ^ p with hk
  set l : Euc (N + 1) → ℝ := fun ξ => ‖ξ‖ ^ p * ‖g ξ‖ with hl
  have hm0 : ∀ ξ, 0 ≤ m ξ := fun ξ => le_min zero_le_two (by positivity)
  have hkl : ∀ ξ, k ξ * l ξ = m ξ * ‖g ξ‖ := fun ξ => by
    simp only [hk, hl]
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp [hm]
    · have : ‖ξ‖ ^ p ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hξ)
      field_simp
  have hpi : (1 : ℝ) ≤ Real.pi ^ 2 := one_le_pow₀ (by linarith [Real.pi_gt_three])
  have hk2 : ∀ ξ, k ξ ^ 2 ≤ 4 * Real.pi ^ 2 * holderKernel N h ξ := fun ξ => by
    have hm2 : m ξ ^ 2 ≤ 4 * Real.pi ^ 2 * min ((h * ‖ξ‖) ^ 2) 1 := by
      rcases le_total ((h * ‖ξ‖) ^ 2) 1 with hc | hc
      · rw [min_eq_left hc]
        calc m ξ ^ 2 ≤ (2 * Real.pi * h * ‖ξ‖) ^ 2 :=
              pow_le_pow_left₀ (hm0 ξ) (min_le_right _ _) 2
          _ = _ := by ring
      · rw [min_eq_right hc]
        calc m ξ ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (hm0 ξ) (min_le_left _ _) 2
          _ ≤ _ := by nlinarith
    simp only [hk, holderKernel]
    rw [div_pow, ← pow_mul, mul_comm p 2, hpN, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hm2 (by positivity)
  have hl2 : ∀ ξ, l ξ ^ 2 = ‖ξ‖ ^ (2 * p) * ‖g ξ‖ ^ 2 := fun ξ => by
    simp only [hl]
    rw [mul_pow, ← pow_mul, mul_comm p 2]
  have hkm : Measurable k := by
    simp only [hk, hm]
    fun_prop
  have hlm : AEStronglyMeasurable l (volume : Measure (Euc (N + 1))) :=
    ((continuous_norm.pow p).aestronglyMeasurable).mul hg.norm
  have hK := holderKernel_integral N hh
  have hk2i : Integrable (fun ξ => k ξ ^ 2) (volume : Measure (Euc (N + 1))) :=
    (hK.1.const_mul (4 * Real.pi ^ 2)).mono' (hkm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ξ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hk2 ξ)
  have hl2i : Integrable (fun ξ => l ξ ^ 2) (volume : Measure (Euc (N + 1))) := by
    simp_rw [hl2]
    exact hp
  have hkL : MemLp k 2 (volume : Measure (Euc (N + 1))) :=
    (memLp_two_iff_integrable_sq hkm.aestronglyMeasurable).2 hk2i
  have hlL : MemLp l 2 (volume : Measure (Euc (N + 1))) :=
    (memLp_two_iff_integrable_sq hlm).2 hl2i
  have cs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := (volume : Measure (Euc (N + 1))))
    (p := (2 : ℝ)) (q := (2 : ℝ)) (f := k) (g := l) (by norm_num [Real.holderConjugate_iff])
    (ae_of_all _ fun ξ => div_nonneg (hm0 ξ) (by positivity))
    (ae_of_all _ fun ξ => mul_nonneg (by positivity) (norm_nonneg _))
    (by simpa only [ENNReal.ofReal_ofNat] using hkL)
    (by simpa only [ENNReal.ofReal_ofNat] using hlL)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at cs
  rw [show (∫ ξ, k ξ * l ξ ∂(volume : Measure (Euc (N + 1)))) =
      ∫ ξ, m ξ * ‖g ξ‖ ∂(volume : Measure (Euc (N + 1)))
    from integral_congr_ae (ae_of_all _ hkl)] at cs
  have hA : 0 ≤ ∫ ξ, k ξ ^ 2 ∂(volume : Measure (Euc (N + 1))) :=
    integral_nonneg fun _ => sq_nonneg _
  have hB : 0 ≤ ∫ ξ, l ξ ^ 2 ∂(volume : Measure (Euc (N + 1))) :=
    integral_nonneg fun _ => sq_nonneg _
  have hsq := pow_le_pow_left₀ (integral_nonneg fun ξ => mul_nonneg (hm0 ξ) (norm_nonneg (g ξ)))
    cs 2
  rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB] at hsq
  refine hsq.trans ?_
  have hkint : ∫ ξ, k ξ ^ 2 ∂(volume : Measure (Euc (N + 1))) ≤
      4 * Real.pi ^ 2 * (h * ∫ ξ, holderKernel N 1 ξ ∂(volume : Measure (Euc (N + 1)))) := by
    rw [← hK.2, ← integral_const_mul]
    exact integral_mono hk2i (hK.1.const_mul _) hk2
  have hl2int : ∫ ξ, l ξ ^ 2 ∂(volume : Measure (Euc (N + 1))) =
      ∫ ξ, ‖ξ‖ ^ (2 * p) * ‖g ξ‖ ^ 2 ∂(volume : Measure (Euc (N + 1))) := by
    simp_rw [hl2]
  rw [hl2int]
  calc (∫ ξ, k ξ ^ 2 ∂(volume : Measure (Euc (N + 1)))) *
        ∫ ξ, ‖ξ‖ ^ (2 * p) * ‖g ξ‖ ^ 2 ∂(volume : Measure (Euc (N + 1)))
      ≤ 4 * Real.pi ^ 2 * (h * ∫ ξ, holderKernel N 1 ξ ∂(volume : Measure (Euc (N + 1)))) *
        ∫ ξ, ‖ξ‖ ^ (2 * p) * ‖g ξ‖ ^ 2 ∂(volume : Measure (Euc (N + 1))) :=
        mul_le_mul_of_nonneg_right hkint (integral_nonneg fun _ => by positivity)
    _ = _ := by ring

end Kernel

/-! ## The inverse Fourier transform of an integrable `L²` class (complex structure only) -/

section Complex

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The inverse Fourier transform is self-adjoint against Schwartz tests (TN's private
`inverse_pairing`, in every dimension). -/
private theorem sobolevEmbed_inverse_pairing (φ : 𝓢(Euc n, ℂ)) {h : Euc n → H}
    (hh : Integrable h (volume : Measure (Euc n))) :
    ∫ ξ, (𝓕⁻ φ) ξ • h ξ ∂(volume : Measure (Euc n)) =
      ∫ x, φ x • (𝓕⁻ h) x ∂(volume : Measure (Euc n)) := by
  have hc : Continuous (fun p : Euc n × Euc n => (-innerₗ (Euc n)) p.1 p.2) :=
    continuous_inner.neg
  have key := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := -(innerₗ (Euc n))) Real.continuous_fourierChar hc
    (φ.integrable (μ := (volume : Measure (Euc n)))) hh
  have hflip : (-innerₗ (Euc n)).flip = -innerₗ (Euc n) := by
    ext a b
    simp [real_inner_comm]
  rw [hflip] at key
  rw [SchwartzMap.fourierInv_coe]
  exact key

/-- A tempered distribution whose Fourier transform is an `L²` class `G` with integrable
`⇑G` is given on every Schwartz test by integration against the inverse transform `𝓕⁻ ⇑G`. -/
theorem sobolevEmbed_apply_eq_integral {f : 𝓢'(Euc n, H)}
    {G : Lp H 2 (volume : Measure (Euc n))} (hfG : 𝓕 f = (G : 𝓢'(Euc n, H)))
    (hG : Integrable (⇑G) (volume : Measure (Euc n))) (φ : 𝓢(Euc n, ℂ)) :
    f φ = ∫ x, φ x • 𝓕⁻ (⇑G) x ∂(volume : Measure (Euc n)) := by
  rw [← sobolevEmbed_inverse_pairing φ hG]
  have e : 𝓕⁻ (𝓕 f) = f := fourierInv_fourier_eq (F := 𝓢'(Euc n, H)) f
  conv_lhs => rw [← e]
  rw [TemperedDistribution.fourierInv_apply, hfG, Lp.toTemperedDistribution_apply]

omit [CompleteSpace H] in
/-- The inverse Fourier transform of an integrable function is continuous. -/
theorem sobolevEmbed_continuous_fourierInv {g : Euc n → H}
    (hg : Integrable g (volume : Measure (Euc n))) : Continuous (𝓕⁻ g) := by
  have h1 : MemLp g 1 (volume : Measure (Euc n)) := memLp_one_iff_integrable.mpr hg
  rw [← Real.Lp.fourierTransformInv_toLp h1]
  exact (Real.Lp.fourierTransformInv (h1.toLp _)).continuous

omit [CompleteSpace H] in
/-- The inverse Fourier transform is bounded by the `L¹` norm. -/
theorem sobolevEmbed_norm_fourierInv_le (g : Euc n → H) (x : Euc n) :
    ‖𝓕⁻ g x‖ ≤ ∫ ξ, ‖g ξ‖ ∂(volume : Measure (Euc n)) := by
  rw [Real.fourierInv_eq_fourier_neg]
  exact Real.norm_fourier_le_integral_norm g (-x)

/-- A square integrable function whose `L²` Fourier transform is integrable agrees almost
everywhere with the inverse Fourier transform of that transform. -/
theorem sobolevEmbed_ae_eq_fourierInv {f : Euc n → H} (hf : MemLp f 2 (volume : Measure (Euc n)))
    (hF : Integrable (⇑(l2Fourier f)) (volume : Measure (Euc n))) :
    f =ᵐ[(volume : Measure (Euc n))] 𝓕⁻ ⇑(l2Fourier f) := by
  have hc := sobolevEmbed_continuous_fourierInv hF
  refine ae_eq_of_integral_contDiff_smul_eq (hf.locallyIntegrable (by norm_num))
    hc.locallyIntegrable ?_
  intro φ hφ hcs
  have hu₁ : HasCompactSupport (fun x => (φ x : ℂ)) := hcs.comp_left Complex.ofReal_zero
  have hu₂ : ContDiff ℝ ∞ (fun x => (φ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hφ
  have hu : ∀ x, hu₁.toSchwartzMap hu₂ x = (φ x : ℂ) := fun _ => rfl
  have e1 := l2Distribution_apply hf (hu₁.toSchwartzMap hu₂)
  rw [sobolevEmbed_apply_eq_integral (fourier_l2Distribution f) hF] at e1
  simp only [hu, Complex.coe_smul] at e1
  exact e1.symm

omit [CompleteSpace H] in
/-- The increment of the inverse Fourier transform of an integrable function:
`‖𝓕⁻ g x - 𝓕⁻ g y‖ ≤ ∫ min 2 (2π ‖x - y‖ ‖ξ‖) ‖g ξ‖`. -/
theorem sobolevEmbed_norm_fourierInv_sub_le {g : Euc n → H}
    (hg : Integrable g (volume : Measure (Euc n))) (x y : Euc n) :
    ‖𝓕⁻ g x - 𝓕⁻ g y‖ ≤
      ∫ ξ, min 2 (2 * Real.pi * ‖x - y‖ * ‖ξ‖) * ‖g ξ‖ ∂(volume : Measure (Euc n)) := by
  set e : Euc n → Euc n → ℂ := fun z ξ =>
    Complex.exp (↑(2 * Real.pi * inner ℝ ξ z) * Complex.I) with he
  have hen : ∀ z ξ, ‖e z ξ‖ = 1 := fun z ξ => by
    simp only [he]
    exact Complex.norm_exp_ofReal_mul_I _
  have ie : ∀ z, Integrable (fun ξ => e z ξ • g ξ) (volume : Measure (Euc n)) := fun z => by
    have hm : Measurable (e z) := by
      simp only [he]
      fun_prop
    refine hg.norm.mono' (hm.aestronglyMeasurable.smul hg.aestronglyMeasurable)
      (ae_of_all _ fun ξ => ?_)
    rw [norm_smul, hen, one_mul]
  have hpt : ∀ ξ, ‖e x ξ - e y ξ‖ ≤ min 2 (2 * Real.pi * ‖x - y‖ * ‖ξ‖) := fun ξ => by
    refine le_min ((norm_sub_le _ _).trans (by rw [hen, hen]; norm_num)) ?_
    have hsplit : e x ξ - e y ξ =
        e y ξ * (Complex.exp (Complex.I * ↑(2 * Real.pi * inner ℝ ξ (x - y))) - 1) := by
      simp only [he]
      rw [mul_sub, mul_one, ← Complex.exp_add, inner_sub_right]
      congr 2
      push_cast
      ring
    rw [hsplit, norm_mul, hen, one_mul]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    have := abs_real_inner_le_norm ξ (x - y)
    calc 2 * Real.pi * |inner ℝ ξ (x - y)| ≤ 2 * Real.pi * (‖ξ‖ * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have hdom : Integrable (fun ξ => min 2 (2 * Real.pi * ‖x - y‖ * ‖ξ‖) * ‖g ξ‖)
      (volume : Measure (Euc n)) := by
    refine (hg.norm.const_mul 2).mono' ?_ (ae_of_all _ fun ξ => ?_)
    · exact ((show Continuous fun ξ : Euc n => min 2 (2 * Real.pi * ‖x - y‖ * ‖ξ‖) by
        fun_prop).aestronglyMeasurable).mul hg.aestronglyMeasurable.norm
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_min zero_le_two (by positivity))
        (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)
  rw [Real.fourierInv_eq', Real.fourierInv_eq', ← integral_sub (ie x) (ie y)]
  refine norm_integral_le_of_norm_le hdom (ae_of_all _ fun ξ => ?_)
  rw [← sub_smul, norm_smul]
  exact mul_le_mul_of_nonneg_right (hpt ξ) (norm_nonneg _)

end Complex

/-! ## The representative of a jet (the jet owner's real structure) -/

section Jet

variable {n p : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [InnerProductSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H]

/-- The split `L¹` bound of the Fourier transform of the base of a jet with `n < 2p`. -/
private theorem jet_l1_bound {J : List (Fin n) → Euc n → H} (hJ : IsHilbertSobolevJet p J)
    (hnp : n < 2 * p) {R : ℝ} (hR : 0 < R) :
    Integrable (⇑(l2Fourier (J []))) (volume : Measure (Euc n)) ∧
    (∫ ξ, ‖l2Fourier (J []) ξ‖ ∂(volume : Measure (Euc n))) ^ 2 ≤ weightConstant n p *
      (R ^ n * hardyJetIntegral J 0 [] + hardyJetIntegral J p [] / R ^ (2 * p - n)) := by
  have h0 := jet_fourier_integrable J hJ (Nat.zero_le p)
  have hp := jet_fourier_integrable J hJ le_rfl
  have e0 := jet_fourier_energy J hJ 0 (Nat.zero_le p)
  have ep := jet_fourier_energy J hJ p le_rfl
  simp only [mul_zero, pow_zero, one_mul] at h0 e0
  obtain ⟨hi, hb⟩ := integral_norm_sq_le hnp (Lp.aestronglyMeasurable _) h0 hp hR
  refine ⟨hi, hb.trans ?_⟩
  rw [e0]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (div_le_div_of_nonneg_right ?_
    (pow_pos hR _).le)) (weightConstant_nonneg n p)
  have h1 : (1 : ℝ) ≤ (2 * Real.pi) ^ (2 * p) :=
    one_le_pow₀ (by linarith [Real.pi_gt_three])
  have hX : 0 ≤ ∫ ξ, ‖ξ‖ ^ (2 * p) * ‖l2Fourier (J []) ξ‖ ^ 2 ∂(volume : Measure (Euc n)) :=
    integral_nonneg fun _ => by positivity
  exact (le_mul_of_one_le_left hX h1).trans_eq ep

/-- For `n < 2p` the `L²` Fourier transform of the base of a jet is integrable. -/
theorem sobolevEmbed_l2Fourier_integrable {J : List (Fin n) → Euc n → H}
    (hJ : IsHilbertSobolevJet p J) (hnp : n < 2 * p) :
    Integrable (⇑(l2Fourier (J []))) (volume : Measure (Euc n)) :=
  (jet_l1_bound hJ hnp one_pos).1

/-- For `n < 2p` the representative of the base of a jet is the inverse Fourier transform of its
`L²` Fourier transform. -/
theorem sobolevEmbed_hilbertRep_eq_fourierInv {J : List (Fin n) → Euc n → H}
    (hJ : IsHilbertSobolevJet p J) (hnp : n < 2 * p) :
    hilbertRep (J []) = 𝓕⁻ ⇑(l2Fourier (J [])) :=
  hilbertRep_eq_of_continuous _ _
    (sobolevEmbed_continuous_fourierInv (sobolevEmbed_l2Fourier_integrable hJ hnp))
    (sobolevEmbed_ae_eq_fourierInv (hJ.memLp [] (Nat.zero_le p))
      (sobolevEmbed_l2Fourier_integrable hJ hnp))

/-- For `n < 2p` the representative of the base of a jet is a continuous version of it. -/
theorem sobolevEmbed_continuous_ae {J : List (Fin n) → Euc n → H}
    (hJ : IsHilbertSobolevJet p J) (hnp : n < 2 * p) :
    Continuous (hilbertRep (J [])) ∧
      hilbertRep (J []) =ᵐ[(volume : Measure (Euc n))] J [] := by
  have hi := sobolevEmbed_l2Fourier_integrable hJ hnp
  rw [sobolevEmbed_hilbertRep_eq_fourierInv hJ hnp]
  exact ⟨sobolevEmbed_continuous_fourierInv hi,
    (sobolevEmbed_ae_eq_fourierInv (hJ.memLp [] (Nat.zero_le p)) hi).symm⟩

end Jet

/-! ## The exported statements -/

/-- A1. For `n < 2p`: the representative is a continuous version, with a sup bound split at a
free frequency radius `R` (the `R`-free form `R = 1` bounds by the norm of order `0` and `p`). -/
theorem jet_embedding (n p : ℕ) (hnp : n < 2 * p) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [InnerProductSpace ℝ H]
      [IsScalarTower ℝ ℂ H] [CompleteSpace H] (J : List (Fin n) → Euc n → H),
      IsHilbertSobolevJet p J →
        Continuous (hilbertRep (J [])) ∧
        hilbertRep (J []) =ᵐ[(volume : Measure (Euc n))] J [] ∧
        ∀ R : ℝ, 0 < R → ∀ x, ‖hilbertRep (J []) x‖ ^ 2 ≤
          C * (R ^ n * hardyJetIntegral J 0 [] + hardyJetIntegral J p [] / R ^ (2 * p - n)) := by
  refine ⟨weightConstant n p, weightConstant_nonneg n p, fun H _ _ _ _ _ J hJ => ?_⟩
  refine ⟨(sobolevEmbed_continuous_ae hJ hnp).1, (sobolevEmbed_continuous_ae hJ hnp).2,
    fun R hR x => ?_⟩
  rw [sobolevEmbed_hilbertRep_eq_fourierInv hJ hnp]
  exact (pow_le_pow_left₀ (norm_nonneg _) (sobolevEmbed_norm_fourierInv_le _ x) 2).trans
    (jet_l1_bound hJ hnp hR).2

/-- Export to TN's `CriticalFourier`: the representative represents the jet's distribution on all
Schwartz tests. Stated in dimension `m + 1` because `CriticalFourier.Space m` is
`EuclideanSpace ℝ (Fin (m + 1))`. -/
theorem jet_represents (m p : ℕ) (hmp : m + 1 < 2 * p) (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [InnerProductSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H]
    (J : List (Fin (m + 1)) → CriticalFourier.Space m → H) (hJ : IsHilbertSobolevJet p J) :
    CriticalFourier.Represents (l2Distribution (J [])) (hilbertRep (J [])) := by
  rw [sobolevEmbed_hilbertRep_eq_fourierInv hJ hmp]
  exact sobolevEmbed_apply_eq_integral (fourier_l2Distribution (J []))
    (sobolevEmbed_l2Fourier_integrable hJ hmp)

/-- C4. Two norms, one trace: if a `K`-valued function is a.e. the image under a bounded
real-linear `ι : Q → K` of the base of a `Q`-valued jet with `n < 2p`, its representative is the
image of the `Q`-representative at every point. The `K` side needs no jet hypothesis. -/
theorem jet_two_norm (n p : ℕ) (hnp : n < 2 * p) (K : Type u) (Q : Type v)
    [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [InnerProductSpace ℝ Q] [IsScalarTower ℝ ℂ Q]
    [CompleteSpace Q] (ι : Q →L[ℝ] K) (fK : Euc n → K) (JQ : List (Fin n) → Euc n → Q)
    (hJ : IsHilbertSobolevJet p JQ)
    (hf : fK =ᵐ[(volume : Measure (Euc n))] (fun x => ι (JQ [] x))) :
    hilbertRep fK = fun x => ι (hilbertRep (JQ []) x) := by
  obtain ⟨hc, hae⟩ := sobolevEmbed_continuous_ae hJ hnp
  refine hilbertRep_eq_of_continuous _ _ (ι.continuous.comp hc) ?_
  filter_upwards [hf, hae] with x h1 h2
  rw [h1, h2]

/-- A2. At `2p = n + 1`: Hölder-1/2 with the top-order seminorm only. -/
theorem jet_holder (n p : ℕ) (hnp : 2 * p = n + 1) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [InnerProductSpace ℝ H]
      [IsScalarTower ℝ ℂ H] [CompleteSpace H] (J : List (Fin n) → Euc n → H),
      IsHilbertSobolevJet p J → ∀ x y : Euc n,
        ‖hilbertRep (J []) x - hilbertRep (J []) y‖ ^ 2 ≤
          C * ‖x - y‖ * hardyJetIntegral J p [] := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have hpN : 2 * p = N + 2 := by omega
  have hlt : N + 1 < 2 * p := by omega
  have hκ : 0 ≤ ∫ ξ, holderKernel N 1 ξ ∂(volume : Measure (Euc (N + 1))) :=
    integral_nonneg (holderKernel_nonneg N 1)
  refine ⟨4 * Real.pi ^ 2 * ∫ ξ, holderKernel N 1 ξ ∂(volume : Measure (Euc (N + 1))),
    by positivity, fun H _ _ _ _ _ J hJ x y => ?_⟩
  rw [sobolevEmbed_hilbertRep_eq_fourierInv hJ hlt]
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have hh : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hb := holder_integral_sq_le hpN (Lp.aestronglyMeasurable (l2Fourier (J [])))
    (jet_fourier_integrable J hJ le_rfl) hh
  have ep := jet_fourier_energy J hJ p le_rfl
  have h1 : (1 : ℝ) ≤ (2 * Real.pi) ^ (2 * p) :=
    one_le_pow₀ (by linarith [Real.pi_gt_three])
  have hX : 0 ≤ ∫ ξ, ‖ξ‖ ^ (2 * p) * ‖l2Fourier (J []) ξ‖ ^ 2
      ∂(volume : Measure (Euc (N + 1))) :=
    integral_nonneg fun _ => by positivity
  calc ‖𝓕⁻ ⇑(l2Fourier (J [])) x - 𝓕⁻ ⇑(l2Fourier (J [])) y‖ ^ 2
      ≤ (∫ ξ, min 2 (2 * Real.pi * ‖x - y‖ * ‖ξ‖) * ‖l2Fourier (J []) ξ‖
          ∂(volume : Measure (Euc (N + 1)))) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _)
          (sobolevEmbed_norm_fourierInv_sub_le (sobolevEmbed_l2Fourier_integrable hJ hlt) x y) 2
    _ ≤ _ := hb
    _ ≤ _ := mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left hX h1).trans_eq ep)
        (by positivity)

end ThermalCrystals.Ground
