import ThermalCrystals.NewtonShellLaw

/-!
# Signed transport: the Euclidean short kernel (P9)

The short kernel of a smear `η` is `w_a = shortKernel η = 1/|x| - (η ∗ η ∗ 1/|·|)(x)`. Write
`u = 1/|x| - w_a` for its smooth part.

* `SmearKernelFacts a η B`: `w_a` is nonnegative and vanishes beyond `2a`, both `w_a` and `u`
  are radially nonincreasing, and `u ≤ B`.
* `smearKernelFacts_of_greenSmear`: every `GreenSmear a η` has these facts for some `B`. The
  two monotonicity facts come from Newton's shell formula
  `u(x) = ∫ ρ(y) / max |x| |y| dy` for the double smear `ρ = η ∗ η`; the bound comes from the
  continuity of `u` on the unit ball and `u ≤ 1/|x|` outside it.
* `shortKernel_transport` (E3): if the new separation is at least `(1+ε)⁻¹` times the old one,
  the short kernel grows by at most `ε (w_a + B)`, and not at all when the old separation is at
  least `2a(1+ε)`.
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal ContDiff Convolution

namespace ThermalCrystals.Ground

namespace Transport

/-- Facts about the Euclidean smear kernel `w_a = shortKernel η = 1/|x| - (η ∗ η ∗ 1/|·|)(x)`.
Write `u = 1/|x| - w_a` for the smooth part. Then `w_a` is nonnegative and vanishes beyond `2a`,
both `w_a` and `u` are radially nonincreasing, and `u ≤ B`. Every `GreenSmear a η` has these
facts for some `B` (`smearKernelFacts_of_greenSmear`). -/
structure SmearKernelFacts (a : ℝ) (η : Phys → ℝ) (B : ℝ) : Prop where
  nonneg : ∀ x : Phys, x ≠ 0 → 0 ≤ shortKernel η x
  zero_outside : ∀ x : Phys, 2 * a ≤ ‖x‖ → shortKernel η x = 0
  antitone : ∀ x y : Phys, 0 < ‖x‖ → ‖x‖ ≤ ‖y‖ → shortKernel η y ≤ shortKernel η x
  smooth_antitone : ∀ x y : Phys, 0 < ‖x‖ → ‖x‖ ≤ ‖y‖ →
    greenBareCoulomb y - shortKernel η y ≤ greenBareCoulomb x - shortKernel η x
  smooth_le : ∀ x : Phys, x ≠ 0 → greenBareCoulomb x - shortKernel η x ≤ B
  bound_nonneg : 0 ≤ B

/-! ### The smooth part through Newton's shell formula -/

private theorem bareCoulomb_locallyIntegrable : LocallyIntegrable greenBareCoulomb volume := by
  refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1)
    (by norm_num [Phys]) (by norm_num [Phys]) ?_ measurable_norm.inv.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun x => by simp [greenBareCoulomb, Real.rpow_neg_one])

/-- The smooth part `u = 1/|x| - w_a` is the Coulomb potential of the double smear. -/
private theorem smoothPart_eq (η : Phys → ℝ) (x : Phys) :
    greenBareCoulomb x - shortKernel η x =
      (greenBareCoulomb ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] greenDoubleSmear η) x := by
  unfold shortKernel
  exact sub_sub_cancel _ _

private theorem smoothPart_continuous {a : ℝ} {η : Phys → ℝ} (hη : GreenSmear a η) :
    Continuous (greenBareCoulomb ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] greenDoubleSmear η) := by
  have hρ := greenDoubleSmear_data hη
  have hc : HasCompactSupport (greenDoubleSmear η) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * a))
      (hρ.support_ball.trans ball_subset_closedBall)
  exact (hc.contDiff_convolution_right _ bareCoulomb_locallyIntegrable hρ.smooth).continuous

/-- The integrand of the shell formula is integrable: it is dominated by `ρ / |x|`. -/
private theorem shell_integrable {b : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear b ρ) {r : ℝ}
    (hr : 0 < r) : Integrable (fun y : Phys => ρ y / max r ‖y‖) volume := by
  have hb : ∀ y : Phys, 0 ≤ ρ y / max r ‖y‖ ∧ ρ y / max r ‖y‖ ≤ r⁻¹ * ρ y := by
    intro y
    have hp := hr.trans_le (le_max_left r ‖y‖)
    refine ⟨div_nonneg (hρ.nonneg y) hp.le, ?_⟩
    rw [div_eq_mul_inv, mul_comm r⁻¹]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hr (le_max_left _ _)) (hρ.nonneg y)
  refine (hρ.integrable.const_mul r⁻¹).mono'
    ((hρ.smooth.continuous.div (continuous_const.max continuous_norm)
      (fun y => (hr.trans_le (le_max_left _ ‖y‖)).ne')).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hb y).1]
  exact (hb y).2

/-- The shell kernel `1/r - 1/max r t` is nonincreasing in `r`. -/
private theorem shell_kernel_antitone {r s t : ℝ} (hr : 0 < r) (hrs : r ≤ s) :
    s⁻¹ - (max s t)⁻¹ ≤ r⁻¹ - (max r t)⁻¹ := by
  have hs : 0 < s := hr.trans_le hrs
  rcases le_or_gt t r with h1 | h1
  · rw [max_eq_left h1, max_eq_left (h1.trans hrs)]
    simp
  · rcases le_or_gt t s with h2 | h2
    · rw [max_eq_left h2, max_eq_right h1.le, sub_self]
      exact sub_nonneg.mpr (inv_anti₀ hr h1.le)
    · rw [max_eq_right h2.le, max_eq_right h1.le]
      linarith [inv_anti₀ hr hrs]

/-- Every smear has the kernel facts, for some bound `B` of the smooth part. Nonnegativity and
vanishing beyond `2a` are the library facts `shortKernel_bounds` and
`shortKernel_zero_outside`; the two monotonicity facts follow from Newton's shell formula; the
bound follows from the continuity of the smooth part and `u ≤ 1/|x|`. -/
theorem smearKernelFacts_of_greenSmear {a : ℝ} {η : Phys → ℝ} (hη : GreenSmear a η) :
    ∃ B : ℝ, SmearKernelFacts a η B := by
  have hρ := greenDoubleSmear_data hη
  have shell : ∀ x : Phys, x ≠ 0 →
      (greenBareCoulomb ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] greenDoubleSmear η) x =
        ∫ y, greenDoubleSmear η y / max ‖x‖ ‖y‖ := (newtonEnclosedMassLaw hρ).1
  obtain ⟨B₀, hB₀⟩ := (isCompact_closedBall (0 : Phys) 1).exists_bound_of_continuousOn
    (smoothPart_continuous hη).continuousOn
  have smooth_anti : ∀ x y : Phys, 0 < ‖x‖ → ‖x‖ ≤ ‖y‖ →
      greenBareCoulomb y - shortKernel η y ≤ greenBareCoulomb x - shortKernel η x := by
    intro x y hx hxy
    have hy : 0 < ‖y‖ := hx.trans_le hxy
    rw [smoothPart_eq, smoothPart_eq, shell x (norm_pos_iff.mp hx), shell y (norm_pos_iff.mp hy)]
    refine integral_mono (shell_integrable hρ hy) (shell_integrable hρ hx) fun z => ?_
    exact div_le_div_of_nonneg_left (hρ.nonneg z) (hx.trans_le (le_max_left _ _))
      (max_le_max_right _ hxy)
  refine ⟨max B₀ 1, fun x hx => (shortKernel_bounds newtonEnclosedMassLaw hη hx).1,
    fun x hx => shortKernel_zero_outside newtonEnclosedMassLaw hη hx, ?_, smooth_anti, ?_,
    le_max_of_le_right zero_le_one⟩
  · intro x y hx hxy
    have hy : 0 < ‖y‖ := hx.trans_le hxy
    have form : ∀ z : Phys, 0 < ‖z‖ → shortKernel η z =
        ∫ p, (‖z‖⁻¹ * greenDoubleSmear η p - greenDoubleSmear η p / max ‖z‖ ‖p‖) := by
      intro z hz
      rw [integral_sub (hρ.integrable.const_mul _) (shell_integrable hρ hz), integral_const_mul,
        hρ.mass_one, mul_one, ← shell z (norm_pos_iff.mp hz)]
      rfl
    rw [form x hx, form y hy]
    refine integral_mono ((hρ.integrable.const_mul _).sub (shell_integrable hρ hy))
      ((hρ.integrable.const_mul _).sub (shell_integrable hρ hx)) fun p => ?_
    have key := mul_le_mul_of_nonneg_left (shell_kernel_antitone (t := ‖p‖) hx hxy) (hρ.nonneg p)
    change ‖y‖⁻¹ * greenDoubleSmear η p - greenDoubleSmear η p / max ‖y‖ ‖p‖ ≤
      ‖x‖⁻¹ * greenDoubleSmear η p - greenDoubleSmear η p / max ‖x‖ ‖p‖
    simp only [div_eq_mul_inv]
    linarith
  · intro x hx
    rcases le_or_gt ‖x‖ 1 with h1 | h1
    · rw [smoothPart_eq]
      exact (le_abs_self _).trans (((Real.norm_eq_abs _).symm.le.trans
        (hB₀ x (mem_closedBall_zero_iff.mpr h1))).trans (le_max_left _ _))
    · have h2 : greenBareCoulomb x ≤ 1 := by
        unfold greenBareCoulomb
        exact inv_le_one_of_one_le₀ h1.le
      have h3 := (shortKernel_bounds newtonEnclosedMassLaw hη hx).1
      exact (by linarith : greenBareCoulomb x - shortKernel η x ≤ 1).trans (le_max_right _ _)

/-- **(E3) Euclidean one-sided kernel comparison (P9).** If the new separation is at least
`(1+ε)⁻¹` times the old one, the short kernel grows by at most `ε (w_a + B)`, and not at all
when the old separation is at least `2a(1+ε)`. Only the monotonicity of `w_a` and of the smooth
part and the bound `B` enter. -/
theorem shortKernel_transport {a : ℝ} {η : Phys → ℝ} {B : ℝ} (h : SmearKernelFacts a η B)
    {ε : ℝ} {x y x' y' : Phys} (hε : 0 ≤ ε) (hxy : x ≠ y)
    (hle : ‖x - y‖ ≤ (1 + ε) * ‖x' - y'‖) :
    shortKernel η (x' - y') - shortKernel η (x - y) ≤
      if ‖x - y‖ < 2 * a * (1 + ε) then ε * (shortKernel η (x - y) + B) else 0 := by
  have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hd : 0 < ‖x - y‖ := norm_pos_iff.mpr hne
  have h1 : (0 : ℝ) < 1 + ε := by linarith
  split_ifs with hlt
  · set z : Phys := (1 + ε)⁻¹ • (x - y) with hz
    have hzn : ‖z‖ = (1 + ε)⁻¹ * ‖x - y‖ := by
      rw [hz, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1.le)]
    have hz0 : 0 < ‖z‖ := by rw [hzn]; positivity
    have hz1 : ‖z‖ ≤ ‖x' - y'‖ := by
      rw [hzn, inv_mul_le_iff₀ h1]; exact hle
    have hz2 : ‖z‖ ≤ ‖x - y‖ := by
      rw [hzn]
      exact mul_le_of_le_one_left hd.le (inv_le_one_of_one_le₀ (by linarith))
    have e1 := h.antitone z (x' - y') hz0 hz1
    have e2 := h.smooth_antitone z (x - y) hz0 hz2
    have e3 := h.smooth_le (x - y) hne
    have hb : greenBareCoulomb z = (1 + ε) * greenBareCoulomb (x - y) := by
      simp only [greenBareCoulomb, hzn, mul_inv, inv_inv]
    rw [hb] at e2
    have e4 := mul_le_mul_of_nonneg_left e3 hε
    nlinarith [e1, e2, e4]
  · have t : (1 + ε) * (2 * a) ≤ (1 + ε) * ‖x' - y'‖ := by linarith [not_lt.mp hlt]
    rw [h.zero_outside _ (le_of_mul_le_mul_left t h1)]
    linarith [h.nonneg (x - y) hne]

end Transport

end ThermalCrystals.Ground
