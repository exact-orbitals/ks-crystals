module

public import ThermalCrystals.Ground.MixedSobolevIterated
public import ThermalCrystals.Ground.SobolevTraceMixedTrace
public import ThermalCrystals.Ground.SobolevTraceEmbedding

/-!
# Functions with two derivatives are bounded and Hölder-1/2 at the origin

For a function with two derivatives in `L²(ℝ³)`, given by the class `v` of its Fourier transform
times `1 + ‖η‖²`:
`besselValue v = 𝓕⁻(w · v)` with `w(η) = (1 + ‖η‖²)⁻¹` (`besselValue_eq_inverse`). The bound is
Cauchy–Schwarz with `w ∈ L²(ℝ³)`. The increment uses
`‖𝓕⁻ g y − 𝓕⁻ g 0‖ ≤ ∫ min 2 (2π ‖y‖ ‖η‖) ‖g η‖` (`sobolevEmbed_norm_fourierInv_sub_le`),
Cauchy–Schwarz, `w² ≤ ‖η‖⁻⁴` and the scaling `∫ min((h‖η‖)², 1) ‖η‖⁻⁴ dη = h · κ` in dimension
three.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Set FourierTransform
open scoped FourierTransform

namespace ThermalCrystals.Ground
namespace EvaluationHolder

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The radial profile `min (s², 1) / s⁴`. -/
def profile (s : ℝ) : ℝ := min (s ^ 2) 1 / s ^ 4

/-- The kernel `min ((r ‖ξ‖)², 1) / ‖ξ‖⁴` at scale `r`. -/
def kernel (r : ℝ) (ξ : R3) : ℝ := min ((r * ‖ξ‖) ^ 2) 1 / ‖ξ‖ ^ 4

theorem kernel_nonneg (r : ℝ) (ξ : R3) : 0 ≤ kernel r ξ :=
  div_nonneg (le_min (by positivity) zero_le_one) (by positivity)

theorem profile_integrable :
    Integrable (fun ξ : R3 => profile ‖ξ‖) (volume : Measure R3) := by
  rw [integrable_fun_norm_addHaar volume]
  simp only [finrank_euclideanSpace_fin]
  let g (s : ℝ) := s ^ (3 - 1) • profile s
  have low : IntegrableOn g (Ioc 0 1) := by
    apply (integrableOn_const (C := (1 : ℝ)) (μ := volume) (s := Ioc (0 : ℝ) 1)
      (by simp)).congr_fun _ measurableSet_Ioc
    intro s hs
    have hp := hs.1
    have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ hp.le hs.2
    change 1 = s ^ (3 - 1) * (min (s ^ 2) 1 / s ^ 4)
    rw [min_eq_left hs2]
    field_simp
  have high : IntegrableOn g (Ioi 1) := by
    have ih := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)
    apply ih.congr_fun _ measurableSet_Ioi
    intro s hs
    have hp : 0 < s := by linarith [mem_Ioi.mp hs]
    have hs2 : 1 ≤ s ^ 2 := one_le_pow₀ (mem_Ioi.mp hs).le
    change s ^ (-2 : ℝ) = s ^ (3 - 1) * (min (s ^ 2) 1 / s ^ 4)
    rw [min_eq_right hs2, show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hp.le]
    simp only [Real.rpow_natCast]
    field_simp
  exact (low.union high).mono_set (Ioi_subset_Ioc_union_Ioi (a := 0) (b := 1))

theorem kernel_scale {r : ℝ} (hr : 0 < r) (ξ : R3) :
    kernel r ξ = r ^ 4 * profile ‖r • ξ‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  unfold kernel profile
  rw [mul_pow r ‖ξ‖ 4, mul_comm (r ^ 4) (‖ξ‖ ^ 4), mul_div_assoc', mul_comm (r ^ 4),
    mul_div_mul_right _ _ (pow_ne_zero _ hr.ne')]

theorem kernel_integral {r : ℝ} (hr : 0 < r) :
    Integrable (kernel r) (volume : Measure R3) ∧
    ∫ ξ, kernel r ξ ∂(volume : Measure R3) = r * ∫ ξ, kernel 1 ξ ∂(volume : Measure R3) := by
  have unit (ξ : R3) : kernel 1 ξ = profile ‖ξ‖ := by simp only [kernel, profile, one_mul]
  have hi : Integrable (fun ξ : R3 => profile ‖r • ξ‖) volume :=
    profile_integrable.comp_smul hr.ne'
  have changeVar := Measure.integral_comp_smul_of_nonneg volume
    (fun ξ : R3 => profile ‖ξ‖) r (hR := hr.le)
  simp only [finrank_euclideanSpace_fin, smul_eq_mul] at changeVar
  constructor
  · exact (hi.const_mul (r ^ 4)).congr (.of_forall fun ξ => (kernel_scale hr ξ).symm)
  · calc ∫ ξ, kernel r ξ ∂(volume : Measure R3)
        = ∫ ξ : R3, r ^ 4 * profile ‖r • ξ‖ := integral_congr_ae (.of_forall (kernel_scale hr))
      _ = r ^ 4 * ((r ^ 3)⁻¹ * ∫ ξ : R3, profile ‖ξ‖) := by rw [integral_const_mul, changeVar]
      _ = r * ∫ ξ : R3, profile ‖ξ‖ := by
          rw [show r ^ 4 = r * r ^ 3 by ring]
          field_simp
      _ = r * ∫ ξ : R3, kernel 1 ξ := by simp_rw [unit]

/-- The weight `w(η) = (1 + ‖η‖²)⁻¹`. -/
def weight (η : R3) : ℝ := (1 + ‖η‖ ^ 2)⁻¹

theorem weight_nonneg (η : R3) : 0 ≤ weight η := inv_nonneg.2 (by positivity)

theorem weight_continuous : Continuous weight :=
  (continuous_const.add (continuous_norm.pow 2)).inv₀ fun x => (show (1:ℝ) + ‖x‖ ^ 2 ≠ 0 by positivity)

theorem weight_memLp : MemLp weight 2 (volume : Measure R3) := by
  apply (memLp_two_iff_integrable_sq weight_continuous.aestronglyMeasurable).mpr
  have h := integrable_rpow_neg_one_add_norm_sq (E := R3) (μ := (volume : Measure R3))
    (r := (4:ℝ)) (by norm_num)
  convert h using 1
  funext y
  unfold weight
  rw [show (-(4:ℝ)/2) = -(2:ℕ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast,
    inv_pow]

/-- Cauchy–Schwarz for a nonnegative square-integrable weight against an `L²` class. -/
theorem integral_mul_norm_sq_le {k : R3 → ℝ} (hk0 : ∀ η, 0 ≤ k η) (hk : MemLp k 2 volume)
    (v : MixedSobolev.SecondVariableL2) :
    (∫ η, k η * ‖v η‖ ∂(volume : Measure R3)) ^ 2 ≤
      (∫ η, k η ^ 2 ∂(volume : Measure R3)) * ‖v‖ ^ 2 := by
  have hv : MemLp (fun η => ‖v η‖) 2 (volume : Measure R3) := (Lp.memLp v).norm
  have cs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := (volume : Measure R3))
    (p := (2 : ℝ)) (q := (2 : ℝ)) (f := k) (g := fun η => ‖v η‖)
    (by norm_num [Real.holderConjugate_iff]) (ae_of_all _ hk0) (ae_of_all _ fun _ => norm_nonneg _)
    (by simpa only [ENNReal.ofReal_ofNat] using hk)
    (by simpa only [ENNReal.ofReal_ofNat] using hv)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at cs
  have hA : 0 ≤ ∫ η, k η ^ 2 ∂(volume : Measure R3) := integral_nonneg fun _ => sq_nonneg _
  have hB : 0 ≤ ∫ η, ‖v η‖ ^ 2 ∂(volume : Measure R3) := integral_nonneg fun _ => sq_nonneg _
  have h0 : 0 ≤ ∫ η, k η * ‖v η‖ ∂(volume : Measure R3) :=
    integral_nonneg fun η => mul_nonneg (hk0 η) (norm_nonneg _)
  have hsq := pow_le_pow_left₀ h0 cs 2
  rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB] at hsq
  rw [sobolevTrace_norm_sq_eq_integral v]
  exact hsq

end EvaluationHolder

open EvaluationHolder in
/-- **The Hölder bound at the origin.** -/
theorem besselValue_holder :
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : MixedSobolev.SecondVariableL2) (y : Phys),
      ‖MixedSobolev.besselValue v y‖ ≤ C * ‖v‖ ∧
      ‖MixedSobolev.besselValue v y - MixedSobolev.besselValue v 0‖ ≤
        C * ‖v‖ * ‖y‖ ^ (1/2 : ℝ) := by
  let κ := ∫ ξ, kernel 1 ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin 3)))
  have hκ : 0 ≤ κ := integral_nonneg (kernel_nonneg 1)
  let W := ∫ η, weight η ^ 2 ∂(volume : Measure (EuclideanSpace ℝ (Fin 3)))
  have hW : 0 ≤ W := integral_nonneg fun _ => sq_nonneg _
  refine ⟨Real.sqrt W + 2 * Real.pi * Real.sqrt κ, by positivity, fun v y => ?_⟩
  let F : Phys → ℂ := fun η => ((1 + ‖η‖ ^ 2)⁻¹ : ℝ) • v η
  have hFn : ∀ η, ‖F η‖ = weight η * ‖v η‖ := fun η => by
    simp only [F, norm_smul, Real.norm_eq_abs, weight]
    rw [abs_of_nonneg (by positivity)]
  have hFi : Integrable F volume := by
    have h := MemLp.smul (r := 1) weight_memLp (Lp.memLp v)
    exact memLp_one_iff_integrable.mp h
  have hval : ∀ x, MixedSobolev.besselValue v x = 𝓕⁻ F x :=
    fun x => MixedSobolev.besselValue_eq_inverse v x
  have hv0 : 0 ≤ ‖v‖ := norm_nonneg _
  constructor
  · rw [hval]
    refine (sobolevEmbed_norm_fourierInv_le F y).trans ?_
    simp_rw [hFn]
    have h := integral_mul_norm_sq_le weight_nonneg weight_memLp v
    have h0 : 0 ≤ ∫ η, weight η * ‖v η‖ := integral_nonneg fun η =>
      mul_nonneg (weight_nonneg η) (norm_nonneg _)
    have : ∫ η, weight η * ‖v η‖ ≤ Real.sqrt W * ‖v‖ := by
      rw [← Real.sqrt_sq h0, ← Real.sqrt_sq hv0, ← Real.sqrt_mul hW]
      exact Real.sqrt_le_sqrt h
    refine this.trans (mul_le_mul_of_nonneg_right ?_ hv0)
    have := mul_nonneg (mul_nonneg two_pos.le Real.pi_pos.le) (Real.sqrt_nonneg κ)
    linarith
  · rcases eq_or_ne y 0 with rfl | hy
    · simp
    have hh : 0 < ‖y‖ := norm_pos_iff.2 hy
    rw [hval, hval]
    refine (sobolevEmbed_norm_fourierInv_sub_le hFi y 0).trans ?_
    rw [sub_zero]
    let m : Phys → ℝ := fun η => min 2 (2 * Real.pi * ‖y‖ * ‖η‖)
    have hm0 : ∀ η, 0 ≤ m η := fun η => le_min zero_le_two (by positivity)
    have e : (∫ η, m η * ‖F η‖) = ∫ η, (m η * weight η) * ‖v η‖ := by
      congr 1; funext η; rw [hFn]; ring
    show ∫ η, m η * ‖F η‖ ≤ _
    rw [e]
    -- the square of the kernel is controlled by the Hölder kernel at scale `‖y‖`
    have hk2 : ∀ η, (m η * weight η) ^ 2 ≤ 4 * Real.pi ^ 2 * kernel ‖y‖ η := fun η => by
      have hm2 : m η ^ 2 ≤ 4 * Real.pi ^ 2 * min ((‖y‖ * ‖η‖) ^ 2) 1 := by
        have hpi : (1 : ℝ) ≤ Real.pi ^ 2 := one_le_pow₀ (by linarith [Real.pi_gt_three])
        rcases le_total ((‖y‖ * ‖η‖) ^ 2) 1 with hc | hc
        · rw [min_eq_left hc]
          calc m η ^ 2 ≤ (2 * Real.pi * ‖y‖ * ‖η‖) ^ 2 :=
                pow_le_pow_left₀ (hm0 η) (min_le_right _ _) 2
            _ = _ := by ring
        · rw [min_eq_right hc]
          calc m η ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (hm0 η) (min_le_left _ _) 2
            _ ≤ _ := by nlinarith
      rcases eq_or_ne η 0 with rfl | hη
      · simp [m, kernel]
      have hηp : 0 < ‖η‖ := norm_pos_iff.2 hη
      have hw2 : weight η ^ 2 ≤ 1 / ‖η‖ ^ 4 := by
        unfold weight
        rw [inv_pow, one_div]
        exact inv_anti₀ (by positivity) (by nlinarith [sq_nonneg ‖η‖])
      have hmin : 0 ≤ min ((‖y‖ * ‖η‖) ^ 2) 1 := le_min (by positivity) zero_le_one
      calc (m η * weight η) ^ 2 = m η ^ 2 * weight η ^ 2 := by ring
        _ ≤ (4 * Real.pi ^ 2 * min ((‖y‖ * ‖η‖) ^ 2) 1) * (1 / ‖η‖ ^ 4) :=
            mul_le_mul hm2 hw2 (sq_nonneg _) (by positivity)
        _ = 4 * Real.pi ^ 2 * kernel ‖y‖ η := by unfold kernel; ring
    have hK := kernel_integral hh
    have hmeas : Measurable fun η : Phys => m η * weight η := by
      simp only [m, weight]; fun_prop
    have hk2i : Integrable (fun η => (m η * weight η) ^ 2) (volume : Measure Phys) :=
      (hK.1.const_mul (4 * Real.pi ^ 2)).mono' (hmeas.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun η => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact hk2 η)
    have hkL : MemLp (fun η => m η * weight η) 2 (volume : Measure Phys) :=
      (memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).2 hk2i
    have cs := integral_mul_norm_sq_le (fun η => mul_nonneg (hm0 η) (weight_nonneg η)) hkL v
    have hint : ∫ η, (m η * weight η) ^ 2 ≤ 4 * Real.pi ^ 2 * (‖y‖ * κ) := by
      rw [← hK.2, ← integral_const_mul]
      exact integral_mono hk2i (hK.1.const_mul _) hk2
    have h0 : 0 ≤ ∫ η, (m η * weight η) * ‖v η‖ := integral_nonneg fun η =>
      mul_nonneg (mul_nonneg (hm0 η) (weight_nonneg η)) (norm_nonneg _)
    have hsq : (∫ η, (m η * weight η) * ‖v η‖) ^ 2 ≤
        ((Real.sqrt W + 2 * Real.pi * Real.sqrt κ) * ‖v‖ * ‖y‖ ^ (1/2 : ℝ)) ^ 2 := by
      refine cs.trans ?_
      have hy2 : (‖y‖ ^ (1/2 : ℝ)) ^ 2 = ‖y‖ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le]; norm_num
      have hκ2 : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt hκ
      calc (∫ η, (m η * weight η) ^ 2) * ‖v‖ ^ 2
          ≤ (4 * Real.pi ^ 2 * (‖y‖ * κ)) * ‖v‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hint (sq_nonneg _)
        _ = (2 * Real.pi * Real.sqrt κ * ‖v‖ * ‖y‖ ^ (1/2 : ℝ)) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, mul_pow, hy2, hκ2]; ring
        _ ≤ _ := by
            refine pow_le_pow_left₀ (by positivity) ?_ 2
            have : 0 ≤ Real.sqrt W * ‖v‖ * ‖y‖ ^ (1/2 : ℝ) := by positivity
            nlinarith
    exact (pow_le_pow_iff_left₀ h0 (by positivity) two_ne_zero).1 hsq

end ThermalCrystals.Ground
