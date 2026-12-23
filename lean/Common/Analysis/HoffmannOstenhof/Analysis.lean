module

public import Common.Analysis.BoundedCompact
public import Common.Analysis.WeakGradConst

/-! # A weighted Cauchy–Schwarz bound for gradients of integrals -/

open MeasureTheory Filter Set Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace ContDiff Convolution

@[expose] public noncomputable section

namespace CoulombSystems.HoffmannOstenhof

open RealAnalysis.WeakGradient RealAnalysis.H1

private theorem inner_toLp_eq_integral
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : α → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ x, ⟪f x, g x⟫_ℝ ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy]

/-- If `‖g‖² ≤ 4 ρ J` pointwise, then the weighted integrals of `g`, `ρ` and `J` satisfy the same
inequality, for every nonnegative weight `w`. -/
theorem weighted_fisher_bound
    {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w ρ J : α → ℝ} {g : α → E}
    (hw : ∀ x, 0 ≤ w x) (hρ : ∀ x, 0 ≤ ρ x) (hJ : ∀ x, 0 ≤ J x)
    (hρw : Integrable (fun x => w x * ρ x) μ)
    (hJw : Integrable (fun x => w x * J x) μ)
    (hgw : Integrable (fun x => w x • g x) μ)
    (hpoint : ∀ᵐ x ∂μ, ‖g x‖ ^ 2 ≤ 4 * ρ x * J x) :
    ‖∫ x, w x • g x ∂μ‖ ^ 2 ≤
      4 * (∫ x, w x * ρ x ∂μ) * (∫ x, w x * J x ∂μ) := by
  let a : α → ℝ := fun x => Real.sqrt (w x * ρ x)
  let b : α → ℝ := fun x => Real.sqrt (w x * J x)
  have ha2 (x : α) : a x ^ 2 = w x * ρ x := Real.sq_sqrt (mul_nonneg (hw x) (hρ x))
  have hb2 (x : α) : b x ^ 2 = w x * J x := Real.sq_sqrt (mul_nonneg (hw x) (hJ x))
  have ham : AEStronglyMeasurable a μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hρw.aestronglyMeasurable
  have hbm : AEStronglyMeasurable b μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hJw.aestronglyMeasurable
  have ha : MemLp a 2 μ := (memLp_two_iff_integrable_sq ham).mpr (by simpa only [ha2] using hρw)
  have hb : MemLp b 2 μ := (memLp_two_iff_integrable_sq hbm).mpr (by simpa only [hb2] using hJw)
  have hnorm : ∀ᵐ x ∂μ, ‖w x • g x‖ ≤ 2 * (a x * b x) := hpoint.mono fun x hx => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw x)]
    apply (sq_le_sq₀ (mul_nonneg (hw x) (norm_nonneg _))
      (mul_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))).mp
    calc
      (w x * ‖g x‖) ^ 2 = w x ^ 2 * ‖g x‖ ^ 2 := mul_pow _ _ _
      _ ≤ w x ^ 2 * (4 * ρ x * J x) := mul_le_mul_of_nonneg_left hx (sq_nonneg _)
      _ = (2 * (a x * b x)) ^ 2 := by rw [mul_pow, mul_pow, ha2, hb2]; ring
  have hab : Integrable (fun x => a x * b x) μ := ha.integrable_mul hb
  have hbound : ‖∫ x, w x • g x ∂μ‖ ≤ 2 * ∫ x, a x * b x ∂μ := by
    calc
      _ ≤ ∫ x, ‖w x • g x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, 2 * (a x * b x) ∂μ := integral_mono_ae hgw.norm (hab.const_mul 2) hnorm
      _ = _ := integral_const_mul _ _
  have hinner : (∫ x, a x * b x ∂μ) = ⟪ha.toLp a, hb.toLp b⟫_ℝ := by
    simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using (inner_toLp_eq_integral ha hb).symm
  have hCS : (∫ x, a x * b x ∂μ) ≤ ‖ha.toLp a‖ * ‖hb.toLp b‖ := by
    rw [hinner]
    exact real_inner_le_norm _ _
  have hfinal := hbound.trans (mul_le_mul_of_nonneg_left hCS (by norm_num : (0 : ℝ) ≤ 2))
  have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2 * (‖ha.toLp a‖ * ‖hb.toLp b‖))).mpr hfinal
  have hna : ‖ha.toLp a‖ ^ 2 = ∫ x, w x * ρ x ∂μ := by
    rw [← real_inner_self_eq_norm_sq, inner_toLp_eq_integral]
    simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, ha2]
  have hnb : ‖hb.toLp b‖ ^ 2 = ∫ x, w x * J x ∂μ := by
    rw [← real_inner_self_eq_norm_sq, inner_toLp_eq_integral]
    simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, hb2]
  convert hs using 1
  rw [mul_pow, mul_pow, hna, hnb]
  ring

end CoulombSystems.HoffmannOstenhof
