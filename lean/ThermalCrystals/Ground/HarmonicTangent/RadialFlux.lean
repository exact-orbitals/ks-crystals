import ThermalCrystals.Ground.HarmonicTangent.Kernel
import Mathlib.Analysis.InnerProductSpace.NormPow

noncomputable section
namespace ThermalCrystals.Ground.HarmonicTangent

open MeasureTheory Filter Topology Set
open scoped Laplacian ContDiff Convolution InnerProductSpace ENNReal Topology

private def radialUnit : Space := EuclideanSpace.basisFun (Fin 3) ℝ 0

private lemma norm_radialUnit : ‖radialUnit‖ = 1 := by
  exact (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one 0

private def radialPart (θ : Mollifier) (r : ℝ) : ℝ := θ.profile (|r| • radialUnit)

private lemma radialPart_norm (θ : Mollifier) (x : Space) : radialPart θ ‖x‖ = θ.profile x := by
  apply θ.radial
  simp [radialPart, norm_smul, norm_radialUnit]

private lemma radialPart_continuous (θ : Mollifier) : Continuous (radialPart θ) :=
  θ.smooth.continuous.comp (continuous_abs.smul continuous_const)

private def radialRadius (θ : Mollifier) : ℝ := max (Classical.choose
  (θ.compact.isCompact.isBounded.subset_closedBall (0 : Space))) 1 + 1

private lemma radialRadius_pos (θ : Mollifier) : 0 < radialRadius θ := by
  dsimp [radialRadius]
  positivity

private lemma radialPart_zero_of_ge (θ : Mollifier) {r : ℝ} (hr : radialRadius θ ≤ r) :
    radialPart θ r = 0 := by
  have hR := Classical.choose_spec (θ.compact.isCompact.isBounded.subset_closedBall (0 : Space))
  change θ.profile (|r| • radialUnit) = 0
  apply image_eq_zero_of_notMem_tsupport
  intro hx
  have hle : ‖(|r| • radialUnit : Space)‖ ≤ Classical.choose
    (θ.compact.isCompact.isBounded.subset_closedBall (0 : Space)) := by simpa using hR hx
  have hr0 : 0 ≤ r := (radialRadius_pos θ).le.trans hr
  rw [norm_smul, norm_radialUnit, mul_one, Real.norm_eq_abs, abs_of_nonneg hr0] at hle
  have hgt : Classical.choose (θ.compact.isCompact.isBounded.subset_closedBall (0 : Space)) < r := by
    dsimp [radialRadius] at hr
    linarith [le_max_left (Classical.choose
      (θ.compact.isCompact.isBounded.subset_closedBall (0 : Space))) 1]
  rw [abs_of_nonneg hr0] at hle
  exact (not_le_of_gt hgt) hle

/-- A compactly supported smooth radial flux associated to a mollifier. -/
def radialFlux (θ : Mollifier) (x : Space) : ℝ :=
  2 * ((∫ u in (0 : ℝ)..radialRadius θ, u * radialPart θ u) -
    ‖x‖ ^ 2 * ∫ t in (0 : ℝ)..1, t * θ.profile (t • x))

lemma radialFlux_smooth (θ : Mollifier) : ContDiff ℝ ∞ (radialFlux θ) := by
  let f : Space → ℝ → ℝ := fun x t => t * θ.profile (t • x)
  have hf : ContDiff ℝ ∞ f.uncurry := by
    exact contDiff_snd.mul (θ.smooth.comp (contDiff_snd.smul contDiff_fst))
  have hi : ContDiff ℝ ∞ (fun x => ∫ t in (0 : ℝ)..1, f x t) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    exact ContDiff.parametric_integral (n := ⊤) (k := Icc (0 : ℝ) 1) isCompact_Icc
      Ioc_subset_Icc_self measure_Ioc_lt_top.ne hf
  exact contDiff_const.mul (contDiff_const.sub ((contDiff_norm_sq ℝ).mul hi))

private lemma radialFlux_primitive (θ : Mollifier) (x : Space) :
    radialFlux θ x = 2 * ((∫ u in (0 : ℝ)..radialRadius θ, u * radialPart θ u) -
      ∫ u in (0 : ℝ)..‖x‖, u * radialPart θ u) := by
  rw [radialFlux]
  congr 3
  by_cases hx : x = 0
  · simp [hx]
  · have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hs := intervalIntegral.integral_comp_mul_right (fun u => u * radialPart θ u)
      (a := (0 : ℝ)) (b := (1 : ℝ)) hr
    have hθ : (∫ t in (0 : ℝ)..1, t * θ.profile (t • x)) =
        ∫ t in (0 : ℝ)..1, t * radialPart θ (t * ‖x‖) := by
      apply intervalIntegral.integral_congr
      intro t ht
      change t * θ.profile (t • x) = t * radialPart θ (t * ‖x‖)
      rw [← radialPart_norm θ (t • x)]
      congr 2
      rw [uIcc_of_le zero_le_one] at ht
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    rw [hθ]
    calc
      ‖x‖ ^ 2 * ∫ t in (0 : ℝ)..1, t * radialPart θ (t * ‖x‖) =
          ‖x‖ * (‖x‖ * ∫ t in (0 : ℝ)..1, t * radialPart θ (t * ‖x‖)) := by ring
      _ = ‖x‖ * ∫ t in (0 : ℝ)..1, (t * ‖x‖) * radialPart θ (t * ‖x‖) := by
        rw [show (fun t => t * ‖x‖ * radialPart θ (t * ‖x‖)) =
          (fun t => ‖x‖ * (t * radialPart θ (t * ‖x‖))) by funext t; ring]
        rw [intervalIntegral.integral_const_mul]
      _ = ‖x‖ * (‖x‖⁻¹ • ∫ u in (0 : ℝ)..1 * ‖x‖, u * radialPart θ u) := by simp [hs]
      _ = ∫ u in (0 : ℝ)..‖x‖, u * radialPart θ u := by
        simp only [zero_mul, one_mul]
        change ‖x‖ * (‖x‖⁻¹ * (∫ u in (0 : ℝ)..‖x‖, u * radialPart θ u)) = _
        rw [← mul_assoc, mul_inv_cancel₀ hr, one_mul]

private lemma radialFlux_zero_of_norm_ge (θ : Mollifier) {x : Space}
    (hx : radialRadius θ ≤ ‖x‖) : radialFlux θ x = 0 := by
  rw [radialFlux_primitive]
  have hint : (∫ u in (0 : ℝ)..‖x‖, u * radialPart θ u) =
      ∫ u in (0 : ℝ)..radialRadius θ, u * radialPart θ u := by
    have hi : IntervalIntegrable (fun u => u * radialPart θ u) volume 0 ‖x‖ :=
      (continuous_id.mul (radialPart_continuous θ)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (f := fun u => u * radialPart θ u) (a := 0) (b := radialRadius θ) (c := ‖x‖)
      ((continuous_id.mul (radialPart_continuous θ)).intervalIntegrable _ _)
      ((continuous_id.mul (radialPart_continuous θ)).intervalIntegrable _ _)]
    have hz : (∫ u in radialRadius θ..‖x‖, u * radialPart θ u) = 0 := by
      calc
        _ = ∫ _ in radialRadius θ..‖x‖, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro u hu
          rw [uIcc_of_le hx] at hu
          change u * radialPart θ u = 0
          rw [radialPart_zero_of_ge θ hu.1, mul_zero]
        _ = 0 := by simp
    rw [hz, add_zero]
  rw [hint]
  simp

lemma radialFlux_compact (θ : Mollifier) : HasCompactSupport (radialFlux θ) := by
  refine (isCompact_closedBall (0 : Space) (radialRadius θ)).of_isClosed_subset isClosed_closure
    (closure_minimal ?_ Metric.isClosed_closedBall)
  intro x hx
  by_contra hn
  have hlt : radialRadius θ < ‖x‖ := by simpa using hn
  exact hx (radialFlux_zero_of_norm_ge θ hlt.le)

private lemma radialPrimitive_hasDerivAt (θ : Mollifier) (r : ℝ) :
    HasDerivAt (fun r => 2 * ((∫ u in (0 : ℝ)..radialRadius θ, u * radialPart θ u) -
      ∫ u in (0 : ℝ)..r, u * radialPart θ u)) (-2 * r * radialPart θ r) r := by
  have hc : Continuous (fun u => u * radialPart θ u) := continuous_id.mul (radialPart_continuous θ)
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 r)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  convert hd.const_sub (∫ u in (0 : ℝ)..radialRadius θ, u * radialPart θ u) |>.const_mul 2 using 1 <;> ring

private lemma radialFlux_fderiv_ne_zero (θ : Mollifier) {x : Space} (hx : x ≠ 0) :
    fderiv ℝ (radialFlux θ) x = (-2 * θ.profile x) • innerSL ℝ x := by
  let H : ℝ → ℝ := fun r => 2 * ((∫ u in (0 : ℝ)..radialRadius θ, u * radialPart θ u) -
    ∫ u in (0 : ℝ)..r, u * radialPart θ u)
  have hn := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  have hn' : HasFDerivAt (fun y : Space => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
    have heq : (fun y : Space => √(‖y‖ ^ 2)) = fun y => ‖y‖ := by
      funext y
      exact Real.sqrt_sq (norm_nonneg y)
    rw [heq] at hn
    convert hn using 1
    norm_num
    module
  have hc := (radialPrimitive_hasDerivAt θ ‖x‖).comp_hasFDerivAt x hn'
  have hfun : H ∘ (fun y : Space => ‖y‖) = radialFlux θ := by
    funext y
    exact (radialFlux_primitive θ y).symm
  rw [hfun] at hc
  have heq : ((-2 * ‖x‖ * radialPart θ ‖x‖) • ‖x‖⁻¹ • innerSL ℝ x) =
      (-2 * θ.profile x) • innerSL ℝ x := by
    rw [radialPart_norm]
    rw [smul_smul]
    congr 1
    field_simp [norm_ne_zero_iff.mpr hx]
  rw [heq] at hc
  exact hc.fderiv

lemma radialFlux_fderiv (θ : Mollifier) (x v : Space) :
    fderiv ℝ (radialFlux θ) x v = -2 * θ.profile x * inner ℝ x v := by
  have heq : fderiv ℝ (radialFlux θ) = fun x => (-2 * θ.profile x) • innerSL ℝ x := by
    apply Continuous.ext_on (dense_compl_singleton (0 : Space))
    · exact ContDiff.continuous_fderiv (radialFlux_smooth θ) (by simp)
    · exact (continuous_const.mul θ.smooth.continuous).smul (innerSL ℝ).continuous
    · intro x hx
      exact radialFlux_fderiv_ne_zero θ hx
  rw [heq]
  rfl

end ThermalCrystals.Ground.HarmonicTangent
