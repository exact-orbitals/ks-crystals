import ThermalCrystals.Ground.ChartCentre
import ThermalCrystals.Ground.GaussTails
import ThermalCrystals.LatticeSums

/-!
# Frequency tails (the part of `frequency_derivative_lower` that does not use (MB))

* §1 `ChartCutoff` and `exists_chartCutoff`.
* §2–§4 Calculus of the weights; Fourier coefficients of smooth compactly supported weights; the
  divergence identity `∫ φ j(c + ·) = -∑ₐ ∫ ∂ₐφ hₐ(c + ·)` for periodic `j = ∑ₐ ∂ₐ hₐ` (in Fourier
  coefficients) against Gaussian-dominated smooth weights (`freqTail_integral_lift_div`).
* §5–§6 Far-region bounds with the explicit rate `e^{-ρ²/(4r²)}`: `freqTail_far` for any measurable
  integrand dominated by `A (1 + |x|²)ᵐ r⁻²ᵏ k_r (n + T)` and vanishing on `B_ρ`;
  `freqTail_far_stress` for `T/2 + S` and `S` against a smooth weight, through
  `T/2 + S = ¼ Δn = ¼ ∑ₐ ∂ₐ J_a` with the derivatives moved onto the weight (no pointwise bound of
  `Δn` is used).
* §7 `frequency_stress_tail`, `frequency_derivative_lower` (2).
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace ThermalCrystals.Ground

open PhysicalBoundary

/-! ## 1. Chart cutoffs -/

/-- A smooth radially nonincreasing cutoff: `1` on `B_{R/2}`, `0` off `B_R`. -/
structure ChartCutoff (R : ℝ) (χ : Phys → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  antitone : ∀ x y, ‖x‖ ≤ ‖y‖ → χ y ≤ χ x
  one : ∀ x, ‖x‖ ≤ R / 2 → χ x = 1
  zero : ∀ x, R ≤ ‖x‖ → χ x = 0

/-- **Chart cutoffs exist** at every radius `R > 0`: `χ(x) = σ((R² - |x|²)/(3R²/4))` with Mathlib's
smooth transition `σ` (`0` on `(-∞, 0]`, `1` on `[1, ∞)`, smooth and monotone). -/
theorem exists_chartCutoff (R : ℝ) (hR : 0 < R) : ∃ χ, ChartCutoff R χ := by
  have hR2 : 0 < 3 * R ^ 2 / 4 := by positivity
  refine ⟨fun x => Real.smoothTransition ((R ^ 2 - ‖x‖ ^ 2) / (3 * R ^ 2 / 4)), ⟨?_, ?_, ?_, ?_⟩⟩
  · exact (Real.smoothTransition.contDiff (n := ⊤)).comp
      ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)
  · intro x y hxy
    apply Real.smoothTransition.monotone
    have : ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxy 2
    exact div_le_div_of_nonneg_right (by linarith) hR2.le
  · intro x hx
    apply Real.smoothTransition.one_of_one_le
    rw [le_div_iff₀ hR2]
    have : ‖x‖ ^ 2 ≤ (R / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
    nlinarith
  · intro x hx
    apply Real.smoothTransition.zero_of_nonpos
    apply div_nonpos_of_nonpos_of_nonneg _ hR2.le
    have : R ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ hR.le hx 2
    linarith

namespace ChartCutoff

variable {R : ℝ} {χ : Phys → ℝ}

theorem freqTail_nonneg (h : ChartCutoff R χ) (x : Phys) : 0 ≤ χ x := by
  set y : Phys := EuclideanSpace.single (0 : Fin 3) (|R| + ‖x‖)
  have hy : ‖y‖ = |R| + ‖x‖ := by
    simp only [y, PiLp.norm_single, Real.norm_eq_abs]
    exact abs_of_nonneg (by positivity)
  have h0 : χ y = 0 := h.zero y (by rw [hy]; linarith [le_abs_self R, norm_nonneg x])
  have h1 := h.antitone x y (by rw [hy]; linarith [abs_nonneg R])
  linarith

theorem freqTail_le_one (h : ChartCutoff R χ) (hR : 0 ≤ R) (x : Phys) : χ x ≤ 1 := by
  have h0 : χ 0 = 1 := h.one 0 (by rw [norm_zero]; linarith)
  have := h.antitone 0 x (by rw [norm_zero]; exact norm_nonneg x)
  linarith

theorem freqTail_hasCompactSupport (h : ChartCutoff R χ) : HasCompactSupport χ :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Phys) |R|) fun x hx => by
    apply h.zero
    rw [mem_closedBall_zero_iff, not_le] at hx
    linarith [le_abs_self R]

theorem freqTail_exists_fderiv_bound (h : ChartCutoff R χ) :
    ∃ B, 0 ≤ B ∧ ∀ x, ‖fderiv ℝ χ x‖ ≤ B := by
  obtain ⟨C, hC⟩ := (h.smooth.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (h.freqTail_hasCompactSupport.fderiv ℝ)
  exact ⟨max C 0, le_max_right _ _, fun x => (hC x).trans (le_max_left _ _)⟩

end ChartCutoff

/-! ## 2. Calculus of the weights -/

/-- The derivative of the Gaussian: `∂_v k_r = gaussGrad v r = -(⟪v,x⟫/r²) k_r`. -/
theorem freqTail_hasFDerivAt_gaussKernel (r : ℝ) (x : Phys) :
    HasFDerivAt (gaussKernel r) ((-(gaussKernel r x / r ^ 2)) • innerSL ℝ x) x := by
  have hfun : gaussKernel r = fun y : Phys => Real.exp (-(1 / (2 * r ^ 2)) * ‖y‖ ^ 2) := by
    funext y
    rw [gaussKernel]
    congr 1
    ring
  have h2 := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (-(1 / (2 * r ^ 2)))).exp
  rw [← hfun] at h2
  refine h2.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  have hv : (2 • innerSL ℝ x) v = 2 * ⟪x, v⟫_ℝ := by
    rw [_root_.smul_apply, innerSL_apply_apply, two_smul, two_mul]
  rw [_root_.smul_apply, _root_.smul_apply, hv,
    _root_.smul_apply, innerSL_apply_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    ← congrFun hfun x]
  by_cases hr : r = 0
  · subst hr; simp
  · field_simp

theorem freqTail_fderiv_gaussKernel (r : ℝ) (x v : Phys) :
    fderiv ℝ (gaussKernel r) x v = gaussGrad v r x := by
  rw [(freqTail_hasFDerivAt_gaussKernel r x).fderiv, gaussGrad, _root_.smul_apply,
    innerSL_apply_apply, smul_eq_mul, real_inner_comm x v]
  ring

theorem freqTail_contDiff_gaussKernel (r : ℝ) : ContDiff ℝ ∞ (gaussKernel r) := by
  have : gaussKernel r = fun y : Phys => Real.exp (-(‖y‖ ^ 2) / (2 * r ^ 2)) := rfl
  rw [this]
  exact Real.contDiff_exp.comp ((contDiff_norm_sq ℝ).neg.div_const _)

/-- The derivative of a radially rescaled function: `∂_v [χ(t x)] = t (∂_v χ)(t x)`. -/
theorem freqTail_hasFDerivAt_scaled {χ : Phys → ℝ} (hχ : Differentiable ℝ χ) (t : ℝ) (x : Phys) :
    HasFDerivAt (fun y => χ (t • y)) (t • fderiv ℝ χ (t • x)) x := by
  have h : HasFDerivAt (fun y => χ (t • y))
      ((fderiv ℝ χ (t • x)).comp (t • ContinuousLinearMap.id ℝ Phys)) x :=
    (hχ (t • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul t)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  rw [ContinuousLinearMap.comp_apply, _root_.smul_apply,
    _root_.smul_apply, ContinuousLinearMap.id_apply, map_smul]

theorem freqTail_fderiv_scaled {χ : Phys → ℝ} (hχ : Differentiable ℝ χ) (t : ℝ) (x v : Phys) :
    fderiv ℝ (fun y => χ (t • y)) x v = t * fderiv ℝ χ (t • x) v := by
  rw [(freqTail_hasFDerivAt_scaled hχ t x).fderiv, _root_.smul_apply, smul_eq_mul]

/-- A function constant on the open ball `B_ρ` has vanishing derivative there. -/
theorem freqTail_fderiv_eq_zero_of_ball {f : Phys → ℝ} {ρ b : ℝ} (hf : ∀ y, ‖y‖ < ρ → f y = b)
    {x : Phys} (hx : ‖x‖ < ρ) : fderiv ℝ f x = 0 := by
  have hev : f =ᶠ[𝓝 x] fun _ => b := by
    have hmem : {y : Phys | ‖y‖ < ρ} ∈ 𝓝 x :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds hx
    filter_upwards [hmem] with y hy
    exact hf y hy
  rw [hev.fderiv_eq, fderiv_const_apply]

/-- A continuous compactly supported function is dominated by a multiple of `k_1`. -/
theorem freqTail_gauss_dom {f : Phys → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∃ B, 0 ≤ B ∧ ∀ x, |f x| ≤ B * gaussKernel 1 x := by
  obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hfc
  obtain ⟨R, hR⟩ := hfc.isCompact.isBounded.subset_closedBall 0
  refine ⟨max C 0 * Real.exp (R ^ 2 / 2), by positivity, fun x => ?_⟩
  by_cases hx : f x = 0
  · rw [hx, abs_zero]
    exact mul_nonneg (by positivity) (gaussKernel_pos 1 x).le
  · have hxR : ‖x‖ ≤ R := by
      have := hR (subset_tsupport f hx)
      rwa [mem_closedBall_zero_iff] at this
    have hsq : ‖x‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxR 2
    have hk : 1 ≤ Real.exp (R ^ 2 / 2) * gaussKernel 1 x := by
      rw [gaussKernel, ← Real.exp_add]
      apply Real.one_le_exp
      linarith
    calc |f x| = ‖f x‖ := (Real.norm_eq_abs _).symm
      _ ≤ max C 0 := (hC x).trans (le_max_left _ _)
      _ ≤ max C 0 * (Real.exp (R ^ 2 / 2) * gaussKernel 1 x) :=
        le_mul_of_one_le_right (le_max_right _ _) hk
      _ = _ := by ring

/-! ## 3. Fourier coefficients of smooth compactly supported weights -/

section Fourier

variable (L : Lattice)

private theorem freqTail_norm_lift_mFourier (n : Fin 3 → ℤ) (y : Phys) :
    ‖L.lift (fun θ => UnitAddTorus.mFourier (-n) θ) y‖ = 1 := by
  rw [lift_mFourier_neg, Complex.norm_exp]
  simp

private theorem freqTail_momentum_neg (n : Fin 3 → ℤ) (a : Fin 3) :
    L.momentum 0 (-n) a = -L.momentum 0 n a := by
  simp [Lattice.momentum, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]

/-- **One integration by parts** against the Fourier character, in a coordinate direction: for
a `C¹` compactly supported weight `F`, the lift coefficients of `∂ₐF` are `i pₐ(n)` times those
of `F`. -/
theorem freqTail_liftCoeff_fderiv {F : Phys → ℂ} (hF : ContDiff ℝ 1 F) (hFc : HasCompactSupport F)
    (a : Fin 3) (n : Fin 3 → ℤ) :
    liftCoeff L (fun y => fderiv ℝ F y (EuclideanSpace.single a 1)) n =
      (Complex.I * (L.momentum 0 n a : ℂ)) * liftCoeff L F n := by
  set e : Phys → ℂ := L.lift (fun θ => UnitAddTorus.mFourier (-n) θ) with he
  have hec : ContDiff ℝ ∞ e := Uniqueness.contDiff_lift_mFourier L (-n)
  have hed : ∀ x, fderiv ℝ e x (EuclideanSpace.single a 1) =
      -(Complex.I * (L.momentum 0 n a : ℂ)) * e x := by
    intro x
    rw [he, Uniqueness.fderiv_lift_mFourier, freqTail_momentum_neg]
    push_cast
    ring
  have hFd : Continuous fun x => fderiv ℝ F x (EuclideanSpace.single a 1) :=
    (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h1 : Integrable (fun x => fderiv ℝ e x (EuclideanSpace.single a 1) * F x) := by
    simp_rw [hed]
    exact ((continuous_const.mul hec.continuous).mul hF.continuous).integrable_of_hasCompactSupport
      (hFc.mul_left (f := fun x => -(Complex.I * (L.momentum 0 n a : ℂ)) * e x))
  have h2 : Integrable (fun x => e x * fderiv ℝ F x (EuclideanSpace.single a 1)) :=
    (hec.continuous.mul hFd).integrable_of_hasCompactSupport
      ((hFc.fderiv_apply ℝ _).mul_left (f := e))
  have h3 : Integrable (fun x => e x * F x) :=
    (hec.continuous.mul hF.continuous).integrable_of_hasCompactSupport (hFc.mul_left (f := e))
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
    (fun x _ => hec.differentiable (by simp) x) (fun x _ => hF.differentiable one_ne_zero x)
  simp only [liftCoeff]
  rw [← he]
  calc ∫ y, fderiv ℝ F y (EuclideanSpace.single a 1) * e y
      = ∫ y, e y * fderiv ℝ F y (EuclideanSpace.single a 1) := by simp_rw [mul_comm]
    _ = -∫ y, fderiv ℝ e y (EuclideanSpace.single a 1) * F y := hibp
    _ = (Complex.I * (L.momentum 0 n a : ℂ)) * ∫ y, F y * e y := by
        simp_rw [hed]
        rw [← integral_neg, ← integral_const_mul]
        congr 1
        funext y
        ring

theorem freqTail_norm_liftCoeff_le (F : Phys → ℂ) (n : Fin 3 → ℤ) :
    ‖liftCoeff L F n‖ ≤ ∫ y, ‖F y‖ := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1
  funext y
  rw [norm_mul, freqTail_norm_lift_mFourier, mul_one]

private def freqTail_D (a : Fin 3) (F : Phys → ℂ) : Phys → ℂ :=
  fun y => fderiv ℝ F y (EuclideanSpace.single a 1)

private theorem freqTail_D_smooth {F : Phys → ℂ} (hF : ContDiff ℝ ∞ F) (a : Fin 3) :
    ContDiff ℝ ∞ (freqTail_D a F) :=
  (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem freqTail_D_compact {F : Phys → ℂ} (hFc : HasCompactSupport F) (a : Fin 3) :
    HasCompactSupport (freqTail_D a F) :=
  hFc.fderiv_apply ℝ _

private theorem freqTail_liftCoeff_D {F : Phys → ℂ} (hF : ContDiff ℝ ∞ F)
    (hFc : HasCompactSupport F) (a : Fin 3) (n : Fin 3 → ℤ) :
    liftCoeff L (freqTail_D a F) n = (Complex.I * (L.momentum 0 n a : ℂ)) * liftCoeff L F n :=
  freqTail_liftCoeff_fderiv L (hF.of_le (by simp)) hFc a n

/-- The lift coefficients of a smooth compactly supported weight are absolutely summable: four
integrations by parts in each coordinate give `|F̃(n)| ≤ C (1 + kin n)⁻²`. -/
theorem freqTail_summable_liftCoeff {F : Phys → ℂ} (hF : ContDiff ℝ ∞ F)
    (hFc : HasCompactSupport F) : Summable fun n => ‖liftCoeff L F n‖ := by
  let G : Fin 3 → Phys → ℂ := fun a =>
    freqTail_D a (freqTail_D a (freqTail_D a (freqTail_D a F)))
  have hG : ∀ a n, liftCoeff L (G a) n = (L.momentum 0 n a : ℂ) ^ 4 * liftCoeff L F n := by
    intro a n
    have s1 := freqTail_D_smooth hF a
    have s2 := freqTail_D_smooth s1 a
    have s3 := freqTail_D_smooth s2 a
    have c1 := freqTail_D_compact hFc a
    have c2 := freqTail_D_compact c1 a
    have c3 := freqTail_D_compact c2 a
    simp only [G]
    rw [freqTail_liftCoeff_D L s3 c3, freqTail_liftCoeff_D L s2 c2, freqTail_liftCoeff_D L s1 c1,
      freqTail_liftCoeff_D L hF hFc]
    have hI : Complex.I ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]
      norm_num
    linear_combination ((L.momentum 0 n a : ℂ) ^ 4 * liftCoeff L F n) * hI
  set B : ℝ := (∫ y, ‖F y‖) + ∑ a, ∫ y, ‖G a y‖
  have hbound : ∀ n, ‖liftCoeff L F n‖ ≤ (2 * B) * (1 + L.kin 0 n) ^ (-(2 : ℝ)) := by
    intro n
    set f := ‖liftCoeff L F n‖ with hf
    have hf0 : 0 ≤ f := norm_nonneg _
    have h0 : f ≤ ∫ y, ‖F y‖ := freqTail_norm_liftCoeff_le L F n
    have hp : ∀ a, L.momentum 0 n a ^ 4 * f ≤ ∫ y, ‖G a y‖ := by
      intro a
      have := freqTail_norm_liftCoeff_le L (G a) n
      rwa [hG, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        show |L.momentum 0 n a| ^ 4 = L.momentum 0 n a ^ 4 by
          rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]] at this
    have hsum : (1 + ∑ a, L.momentum 0 n a ^ 4) * f ≤ B := by
      have := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hp a
      rw [← Finset.sum_mul] at this
      simp only [B]
      nlinarith
    have hkin : L.kin 0 n = (1 / 2) * ∑ a, L.momentum 0 n a ^ 2 := rfl
    have hK : 0 ≤ L.kin 0 n := kin_nonneg L 0 n
    have hsq : (1 + L.kin 0 n) ^ 2 ≤ 2 * (1 + ∑ a, L.momentum 0 n a ^ 4) := by
      rw [hkin]
      simp only [Fin.sum_univ_three]
      set u := L.momentum 0 n 0 ^ 2
      set v := L.momentum 0 n 1 ^ 2
      set w := L.momentum 0 n 2 ^ 2
      have hu : L.momentum 0 n 0 ^ 4 = u ^ 2 := by simp only [u]; ring
      have hv : L.momentum 0 n 1 ^ 4 = v ^ 2 := by simp only [v]; ring
      have hw : L.momentum 0 n 2 ^ 4 = w ^ 2 := by simp only [w]; ring
      rw [hu, hv, hw]
      nlinarith [sq_nonneg (u - v), sq_nonneg (v - w), sq_nonneg (u - w),
        sq_nonneg ((u + v + w) / 2 - 1)]
    have hpos : 0 < (1 + L.kin 0 n) ^ 2 := by positivity
    rw [Real.rpow_neg (by positivity), Real.rpow_two, ← div_eq_mul_inv, le_div_iff₀ hpos]
    nlinarith
  obtain ⟨C, hC⟩ := tsum_rpow_kin_le L (s := 2) (by norm_num)
  have hs := (hC 0 (fun i _ => ⟨le_rfl, zero_lt_one⟩)).1
  exact (hs.mul_left (2 * B)).of_nonneg_of_le (fun _ => norm_nonneg _) hbound

private theorem freqTail_norm_coeff_le (h : Cell → ℂ) (m : Fin 3 → ℤ) :
    ‖coeff h m‖ ≤ ∫ θ, ‖h θ‖ ∂μcell := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1
  funext θ
  rw [norm_mul, norm_mFourier_apply, one_mul]

private theorem freqTail_ofReal_integral_shift (c : Phys) (ψ : Phys → ℝ) (u : Cell → ℝ) :
    ((∫ x, ψ x * L.lift u (c + x) : ℝ) : ℂ) =
      ∫ y, ((ψ (y - c) : ℝ) : ℂ) * L.lift (fun θ => (u θ : ℂ)) y := by
  rw [← integral_complex_ofReal]
  conv_rhs => rw [← integral_add_left_eq_self _ c]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [add_sub_cancel_left, Lattice.lift]
  push_cast
  ring

private theorem freqTail_fderiv_shift_ofReal {φ : Phys → ℝ} (hφ : Differentiable ℝ φ)
    (c y v : Phys) :
    fderiv ℝ (fun y => ((φ (y - c) : ℝ) : ℂ)) y v = ((fderiv ℝ φ (y - c) v : ℝ) : ℂ) := by
  have h : HasFDerivAt (fun y => ((φ (y - c) : ℝ) : ℂ))
      (Complex.ofRealCLM.comp ((fderiv ℝ φ (y - c)).comp (ContinuousLinearMap.id ℝ Phys))) y :=
    Complex.ofRealCLM.hasFDerivAt.comp y
      ((hφ (y - c)).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const c))
  rw [h.fderiv]
  rfl

/-- **Divergence identity against a compactly supported smooth weight.** If on the cell
`j = ∑ₐ ∂ₐ hₐ` in the sense of Fourier coefficients, then for a smooth compactly supported real
weight `φ` and every physical centre `c`, `∫ φ(x) j(c + x) dx = -∑ₐ ∫ ∂ₐφ(x) hₐ(c + x) dx`. -/
theorem freqTail_integral_lift_div_of_compact {φ : Phys → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) {j : Cell → ℝ} {h : Fin 3 → Cell → ℝ}
    (hj : Integrable j μcell) (hh : ∀ a, Integrable (h a) μcell)
    (hcoeff : ∀ n, coeff (fun θ => (j θ : ℂ)) n =
      ∑ a, Complex.I * (L.momentum 0 n a : ℂ) * coeff (fun θ => (h a θ : ℂ)) n)
    (c : Phys) :
    ∫ x, φ x * L.lift j (c + x) =
      -∑ a, ∫ x, fderiv ℝ φ x (EuclideanSpace.single a 1) * L.lift (h a) (c + x) := by
  set F : Phys → ℂ := fun y => ((φ (y - c) : ℝ) : ℂ) with hFdef
  have hF : ContDiff ℝ ∞ F :=
    Complex.ofRealCLM.contDiff.comp (hφ.comp (contDiff_id.sub contDiff_const))
  have hFc : HasCompactSupport F := by
    have := (hφc.comp_homeomorph (Homeomorph.subRight c)).comp_left
      (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero
    exact this
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hFa : ∀ a, (fun y => ((fderiv ℝ φ (y - c) (EuclideanSpace.single a 1) : ℝ) : ℂ)) =
      fun y => fderiv ℝ F y (EuclideanSpace.single a 1) := fun a => by
    funext y
    rw [freqTail_fderiv_shift_ofReal hφd]
  obtain ⟨B, hB0, hB⟩ := freqTail_gauss_dom hφ.continuous hφc
  have hdom : ∀ y, ‖F y‖ ≤ B * gaussKernel 1 (y - c) := fun y => by
    simp only [F, Complex.norm_real, Real.norm_eq_abs]
    exact hB (y - c)
  have e1 : ∫ y, ((φ (y - c) : ℝ) : ℂ) * L.lift (fun θ => (j θ : ℂ)) y =
      ∑' n, liftCoeff L F n * coeff (fun θ => (j θ : ℂ)) (-n) :=
    integral_gauss_lift_eq_tsum L c one_pos hB0 hF.continuous.aestronglyMeasurable hdom
      (freqTail_summable_liftCoeff L hF hFc) hj.ofReal
  have hda : ∀ a, ContDiff ℝ ∞ (fun x => fderiv ℝ φ x (EuclideanSpace.single a 1)) := fun a =>
    (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have e2 : ∀ a, ∫ y, ((fderiv ℝ φ (y - c) (EuclideanSpace.single a 1) : ℝ) : ℂ) *
      L.lift (fun θ => (h a θ : ℂ)) y =
      ∑' n, (Complex.I * (L.momentum 0 n a : ℂ)) * liftCoeff L F n *
        coeff (fun θ => (h a θ : ℂ)) (-n) := by
    intro a
    obtain ⟨Ba, hBa0, hBa⟩ := freqTail_gauss_dom (hda a).continuous (hφc.fderiv_apply ℝ _)
    have hdoma : ∀ y, ‖((fderiv ℝ φ (y - c) (EuclideanSpace.single a 1) : ℝ) : ℂ)‖ ≤
        Ba * gaussKernel 1 (y - c) := fun y => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hBa (y - c)
    have hsum : Summable fun n => ‖liftCoeff L
        (fun y => ((fderiv ℝ φ (y - c) (EuclideanSpace.single a 1) : ℝ) : ℂ)) n‖ := by
      rw [hFa a]
      exact freqTail_summable_liftCoeff L (freqTail_D_smooth hF a) (freqTail_D_compact hFc a)
    have hmeas : AEStronglyMeasurable
        (fun y => ((fderiv ℝ φ (y - c) (EuclideanSpace.single a 1) : ℝ) : ℂ)) volume :=
      (Complex.continuous_ofReal.comp ((hda a).continuous.comp
        (continuous_id.sub continuous_const))).aestronglyMeasurable
    have hha : Integrable (fun θ => (h a θ : ℂ)) μcell := (hh a).ofReal
    rw [integral_gauss_lift_eq_tsum L c one_pos hBa0 hmeas hdoma hsum hha]
    refine tsum_congr fun n => ?_
    rw [hFa a, freqTail_liftCoeff_fderiv L (hF.of_le (by simp)) hFc a n]
  have hsa : ∀ a, Summable fun n => (Complex.I * (L.momentum 0 n a : ℂ)) * liftCoeff L F n *
      coeff (fun θ => (h a θ : ℂ)) (-n) := by
    intro a
    have hs := freqTail_summable_liftCoeff L (freqTail_D_smooth hF a) (freqTail_D_compact hFc a)
    refine Summable.of_norm_bounded (hs.mul_right (∫ θ, ‖(h a θ : ℂ)‖ ∂μcell)) fun n => ?_
    rw [norm_mul, ← freqTail_liftCoeff_D L hF hFc a n]
    exact mul_le_mul_of_nonneg_left (freqTail_norm_coeff_le _ _) (norm_nonneg _)
  have hkey : ∑' n, liftCoeff L F n * coeff (fun θ => (j θ : ℂ)) (-n) =
      -∑ a, ∑' n, (Complex.I * (L.momentum 0 n a : ℂ)) * liftCoeff L F n *
        coeff (fun θ => (h a θ : ℂ)) (-n) := by
    rw [← Summable.tsum_finsetSum fun a _ => hsa a, ← tsum_neg]
    refine tsum_congr fun n => ?_
    rw [hcoeff, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [freqTail_momentum_neg]
    push_cast
    ring
  have hC : ((∫ x, φ x * L.lift j (c + x) : ℝ) : ℂ) =
      ((-∑ a, ∫ x, fderiv ℝ φ x (EuclideanSpace.single a 1) * L.lift (h a) (c + x) : ℝ) : ℂ) := by
    rw [freqTail_ofReal_integral_shift L c φ j, e1, hkey, Complex.ofReal_neg, Complex.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [freqTail_ofReal_integral_shift L c _ (h a), e2 a]
  exact_mod_cast hC

end Fourier

/-! ## 4. The divergence identity for Gaussian-dominated weights -/

section Divergence

variable (L : Lattice)

/-- **Divergence identity against a Gaussian-dominated smooth weight.** As
`freqTail_integral_lift_div_of_compact`, for a smooth weight `φ` such that `φ` and its coordinate
derivatives are bounded by `B k_s`. The weight is cut off by `χ(x/(N+1))` and the identity passes
to the limit by dominated convergence. -/
theorem freqTail_integral_lift_div {φ : Phys → ℝ} (hφ : ContDiff ℝ ∞ φ) {s B : ℝ} (hs : 0 < s)
    (hB : 0 ≤ B) (hφb : ∀ x, |φ x| ≤ B * gaussKernel s x)
    (hdφb : ∀ a x, |fderiv ℝ φ x (EuclideanSpace.single a 1)| ≤ B * gaussKernel s x)
    {j : Cell → ℝ} {h : Fin 3 → Cell → ℝ}
    (hj : Integrable j μcell) (hh : ∀ a, Integrable (h a) μcell)
    (hcoeff : ∀ n, coeff (fun θ => (j θ : ℂ)) n =
      ∑ a, Complex.I * (L.momentum 0 n a : ℂ) * coeff (fun θ => (h a θ : ℂ)) n)
    (c : Phys) :
    ∫ x, φ x * L.lift j (c + x) =
      -∑ a, ∫ x, fderiv ℝ φ x (EuclideanSpace.single a 1) * L.lift (h a) (c + x) := by
  obtain ⟨χ, hχ⟩ := exists_chartCutoff 1 one_pos
  obtain ⟨B₁, hB₁0, hB₁⟩ := hχ.freqTail_exists_fderiv_bound
  have hχd : Differentiable ℝ χ := hχ.smooth.differentiable (by simp)
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  set t : ℕ → ℝ := fun N => 1 / ((N : ℝ) + 1) with ht
  have ht0 : ∀ N, 0 < t N := fun N => by simp only [ht]; positivity
  have ht1 : ∀ N, t N ≤ 1 := fun N => by
    simp only [ht]
    rw [div_le_one (by positivity)]
    linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
  set ψ : ℕ → Phys → ℝ := fun N x => χ (t N • x) with hψ
  have hψs : ∀ N, ContDiff ℝ ∞ (ψ N) := fun N => hχ.smooth.comp (contDiff_const_smul (t N))
  have hψc : ∀ N, HasCompactSupport (ψ N) := fun N =>
    HasCompactSupport.intro (isCompact_closedBall (0 : Phys) ((N : ℝ) + 1)) fun x hx => by
      apply hχ.zero
      rw [mem_closedBall_zero_iff, not_le] at hx
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ht0 N)]
      simp only [ht]
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      linarith
  have hψ01 : ∀ N x, 0 ≤ ψ N x ∧ ψ N x ≤ 1 := fun N x =>
    ⟨hχ.freqTail_nonneg _, hχ.freqTail_le_one zero_le_one _⟩
  have hdψ : ∀ N x (a : Fin 3), fderiv ℝ (ψ N) x (EuclideanSpace.single a 1) =
      t N * fderiv ℝ χ (t N • x) (EuclideanSpace.single a 1) := fun N x a =>
    freqTail_fderiv_scaled hχd (t N) x _
  have hdψb : ∀ N x (a : Fin 3), |fderiv ℝ (ψ N) x (EuclideanSpace.single a 1)| ≤ B₁ := by
    intro N x a
    rw [hdψ, abs_mul, abs_of_pos (ht0 N)]
    have h1 : |fderiv ℝ χ (t N • x) (EuclideanSpace.single a 1)| ≤ B₁ := by
      rw [← Real.norm_eq_abs]
      refine ((fderiv ℝ χ (t N • x)).le_opNorm _).trans ?_
      rw [PiLp.norm_single, norm_one, mul_one]
      exact hB₁ _
    calc t N * |fderiv ℝ χ (t N • x) (EuclideanSpace.single a 1)| ≤ 1 * B₁ :=
          mul_le_mul (ht1 N) h1 (abs_nonneg _) zero_le_one
      _ = B₁ := one_mul _
  have hdφN : ∀ N x (a : Fin 3), fderiv ℝ (fun y => φ y * ψ N y) x (EuclideanSpace.single a 1) =
      φ x * fderiv ℝ (ψ N) x (EuclideanSpace.single a 1) +
        ψ N x * fderiv ℝ φ x (EuclideanSpace.single a 1) := by
    intro N x a
    have := fderiv_mul (hφd x) ((hψs N).differentiable (by simp) x)
    change fderiv ℝ (φ * ψ N) x _ = _
    rw [this]
    rfl
  -- eventual equalities at a fixed point
  have hev : ∀ x, ∀ᶠ N in atTop, ψ N x = 1 ∧ fderiv ℝ (ψ N) x = 0 := by
    intro x
    have hlim : Tendsto (fun N : ℕ => t N * ‖x‖) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const ‖x‖
      rwa [zero_mul] at this
    filter_upwards [hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with N hN
    have hnorm : ‖t N • x‖ = t N * ‖x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ht0 N)]
    refine ⟨hχ.one _ (by rw [hnorm]; linarith), ?_⟩
    have hloc : ∀ y, ‖y‖ < 1 / (2 * t N) → ψ N y = 1 := by
      intro y hy
      apply hχ.one
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ht0 N)]
      rw [lt_div_iff₀ (by linarith [ht0 N])] at hy
      linarith
    refine freqTail_fderiv_eq_zero_of_ball hloc ?_
    rw [lt_div_iff₀ (by linarith [ht0 N])]
    linarith
  have hint : ∀ {f : Phys → ℝ} {B' : ℝ} {u : Cell → ℝ}, 0 ≤ B' → Continuous f →
      (∀ x, |f x| ≤ B' * gaussKernel s x) → Integrable u μcell →
      Integrable (fun x => f x * L.lift u (c + x)) := fun hB' hf hb hu =>
    integrable_gauss_mul_lift L c hs hB' hf hb hu
  -- the compactly supported identities
  have hN : ∀ N : ℕ, ∫ x, (φ x * ψ N x) * L.lift j (c + x) =
      -∑ a, ∫ x, fderiv ℝ (fun y => φ y * ψ N y) x (EuclideanSpace.single a 1) *
        L.lift (h a) (c + x) := fun N =>
    freqTail_integral_lift_div_of_compact L (hφ.mul (hψs N)) (hψc N).mul_left hj hh hcoeff c
  -- limit of the left side
  have hL : Tendsto (fun N : ℕ => ∫ x, (φ x * ψ N x) * L.lift j (c + x)) atTop
      (𝓝 (∫ x, φ x * L.lift j (c + x))) := by
    have hI := hint hB hφ.continuous hφb hj
    refine tendsto_integral_of_dominated_convergence (fun x => ‖φ x * L.lift j (c + x)‖)
      (fun N => ?_) hI.norm (fun N => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · refine (hint hB (hφ.continuous.mul (hψs N).continuous) (fun x => ?_) hj).aestronglyMeasurable
      change |φ x * ψ N x| ≤ _
      rw [abs_mul, abs_of_nonneg (hψ01 N x).1]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hψ01 N x).2).trans (hφb x)
    · rw [norm_mul, norm_mul, norm_mul, Real.norm_eq_abs (ψ N x), abs_of_nonneg (hψ01 N x).1]
      gcongr
      exact mul_le_of_le_one_right (norm_nonneg _) (hψ01 N x).2
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev x] with N hN
      rw [hN.1, mul_one]
  -- limit of each term on the right side
  have hR : ∀ a, Tendsto (fun N : ℕ => ∫ x, fderiv ℝ (fun y => φ y * ψ N y) x
      (EuclideanSpace.single a 1) * L.lift (h a) (c + x)) atTop
      (𝓝 (∫ x, fderiv ℝ φ x (EuclideanSpace.single a 1) * L.lift (h a) (c + x))) := by
    intro a
    have hda : Continuous fun x => fderiv ℝ φ x (EuclideanSpace.single a 1) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hbd : Integrable fun x => (B₁ * |φ x| + |fderiv ℝ φ x (EuclideanSpace.single a 1)|) *
        L.lift (fun θ => |h a θ|) (c + x) := by
      refine hint (mul_nonneg (add_nonneg hB₁0 zero_le_one) hB)
        ((continuous_const.mul hφ.continuous.abs).add hda.abs) (fun x => ?_) (hh a).abs
      rw [abs_of_nonneg (by positivity)]
      have := hφb x
      have := hdφb a x
      nlinarith
    refine tendsto_integral_of_dominated_convergence _ (fun N => ?_) hbd
      (fun N => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · have hc : Continuous fun x => fderiv ℝ (fun y => φ y * ψ N y) x (EuclideanSpace.single a 1) :=
        ((hφ.mul (hψs N)).continuous_fderiv (by simp)).clm_apply continuous_const
      refine (hint (mul_nonneg (add_nonneg hB₁0 zero_le_one) hB) hc (fun x => ?_)
        (hh a)).aestronglyMeasurable
      rw [hdφN]
      have h1 := hdψb N x a
      have h2 := hφb x
      have h3 := hdφb a x
      have h4 := hψ01 N x
      calc |φ x * fderiv ℝ (ψ N) x (EuclideanSpace.single a 1) +
            ψ N x * fderiv ℝ φ x (EuclideanSpace.single a 1)|
          ≤ |φ x| * B₁ + 1 * |fderiv ℝ φ x (EuclideanSpace.single a 1)| := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul, abs_of_nonneg h4.1]
            gcongr
            exact h4.2
        _ ≤ (B₁ + 1) * B * gaussKernel s x := by nlinarith [abs_nonneg (φ x)]
    · rw [norm_mul, hdφN, Real.norm_eq_abs, Real.norm_eq_abs]
      change _ ≤ _ * |L.lift (h a) (c + x)|
      gcongr
      have h1 := hdψb N x a
      have h4 := hψ01 N x
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg h4.1]
      have : |φ x| * |fderiv ℝ (ψ N) x (EuclideanSpace.single a 1)| ≤ B₁ * |φ x| := by
        rw [mul_comm B₁]
        exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      have : ψ N x * |fderiv ℝ φ x (EuclideanSpace.single a 1)| ≤
          |fderiv ℝ φ x (EuclideanSpace.single a 1)| :=
        mul_le_of_le_one_left (abs_nonneg _) h4.2
      linarith
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev x] with N hN
      rw [hdφN, hN.1, hN.2, _root_.zero_apply, mul_zero, zero_add, one_mul]
  have hRsum := (tendsto_finsetSum Finset.univ fun a _ => hR a).neg
  refine tendsto_nhds_unique hL ?_
  simp_rw [hN]
  exact hRsum

end Divergence

/-! ## 5. Gaussian absorption of polynomial and inverse-radius factors -/

section Absorb

private theorem freqTail_poly_exp_le (m : ℕ) {β : ℝ} (hβ : 0 < β) {u : ℝ} (hu : 0 ≤ u) :
    (1 + u) ^ m * Real.exp (-(β * u)) ≤ m.factorial * Real.exp β / β ^ m := by
  have h := Real.pow_div_factorial_le_exp (β * (1 + u)) (by positivity) m
  rw [div_le_iff₀ (by positivity), mul_pow] at h
  have he : Real.exp (β * (1 + u)) = Real.exp β * Real.exp (β * u) := by
    rw [← Real.exp_add]
    ring_nf
  have hx : Real.exp (β * u) * Real.exp (-(β * u)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [le_div_iff₀ (pow_pos hβ m)]
  calc (1 + u) ^ m * Real.exp (-(β * u)) * β ^ m
      = (β ^ m * (1 + u) ^ m) * Real.exp (-(β * u)) := by ring
    _ ≤ (Real.exp (β * (1 + u)) * m.factorial) * Real.exp (-(β * u)) := by gcongr
    _ = m.factorial * Real.exp β * (Real.exp (β * u) * Real.exp (-(β * u))) := by rw [he]; ring
    _ = m.factorial * Real.exp β := by rw [hx, mul_one]

private theorem freqTail_inv_pow_exp_le (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) {r : ℝ} (hr : 0 < r) :
    1 / r ^ (2 * k) * Real.exp (-(3 * ρ ^ 2 / 8) / r ^ 2) ≤
      (8 / ρ ^ 2) ^ k * k.factorial * Real.exp (-ρ ^ 2 / 4 / r ^ 2) := by
  have hρ' : ρ ≠ 0 := hρ.ne'
  have hr' : r ≠ 0 := hr.ne'
  set w : ℝ := ρ ^ 2 / (8 * r ^ 2) with hw
  have hw0 : 0 ≤ w := by positivity
  have h := Real.pow_div_factorial_le_exp w hw0 k
  rw [div_le_iff₀ (by positivity)] at h
  have h1 : 1 / r ^ (2 * k) = (8 / ρ ^ 2) ^ k * w ^ k := by
    rw [← mul_pow, show 8 / ρ ^ 2 * w = 1 / r ^ 2 by rw [hw]; field_simp, div_pow, one_pow,
      ← pow_mul]
  have h2 : Real.exp (-(3 * ρ ^ 2 / 8) / r ^ 2) =
      Real.exp (-w) * (Real.exp (-w) * Real.exp (-w)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [hw]
    field_simp
    ring
  have h3 : Real.exp (-ρ ^ 2 / 4 / r ^ 2) = Real.exp (-w) * Real.exp (-w) := by
    rw [← Real.exp_add]
    congr 1
    rw [hw]
    field_simp
    ring
  have hx : Real.exp w * Real.exp (-w) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [h1, h2, h3]
  calc (8 / ρ ^ 2) ^ k * w ^ k * (Real.exp (-w) * (Real.exp (-w) * Real.exp (-w)))
      ≤ (8 / ρ ^ 2) ^ k * (Real.exp w * k.factorial) *
          (Real.exp (-w) * (Real.exp (-w) * Real.exp (-w))) := by gcongr
    _ = (8 / ρ ^ 2) ^ k * k.factorial * (Real.exp (-w) * Real.exp (-w)) *
          (Real.exp w * Real.exp (-w)) := by ring
    _ = _ := by rw [hx, mul_one]

private theorem freqTail_gaussKernel_two_mul (R : ℝ) (hR : 0 < R) (x : Phys) :
    gaussKernel (2 * R) x = Real.exp (-(1 / (8 * R ^ 2) * ‖x‖ ^ 2)) := by
  rw [gaussKernel]
  congr 1
  have : R ≠ 0 := hR.ne'
  field_simp
  ring

private theorem freqTail_gaussKernel_four_mul (R : ℝ) (hR : 0 < R) (x : Phys) :
    gaussKernel (4 * R) x = Real.exp (-(1 / (32 * R ^ 2) * ‖x‖ ^ 2)) := by
  rw [gaussKernel]
  congr 1
  have : R ≠ 0 := hR.ne'
  field_simp
  ring

/-- Polynomial factors are absorbed by doubling the Gaussian scale, uniformly in `0 < r ≤ R`. -/
theorem freqTail_poly_gauss_le (m : ℕ) {R : ℝ} (hR : 0 < R) :
    ∃ P ≥ (0 : ℝ), ∀ r x, 0 < r → r ≤ R →
      (1 + ‖x‖ ^ 2) ^ m * gaussKernel r x ≤ P * gaussKernel (2 * R) x := by
  set β : ℝ := 1 / (8 * R ^ 2) with hβ
  have hβ0 : 0 < β := by positivity
  refine ⟨m.factorial * Real.exp β / β ^ m, by positivity, fun r x hr hrR => ?_⟩
  have hu0 : 0 ≤ ‖x‖ ^ 2 := by positivity
  have hkr : gaussKernel r x ≤ Real.exp (-(β * ‖x‖ ^ 2)) * Real.exp (-(β * ‖x‖ ^ 2)) := by
    rw [gaussKernel, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have hr2 : r ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hr.le hrR 2
    have h2 : 2 * (β * ‖x‖ ^ 2) ≤ ‖x‖ ^ 2 / (2 * r ^ 2) := by
      rw [hβ, show 2 * (1 / (8 * R ^ 2) * ‖x‖ ^ 2) = ‖x‖ ^ 2 / (4 * R ^ 2) by
        field_simp; ring]
      exact div_le_div_of_nonneg_left hu0 (by positivity) (by nlinarith)
    rw [neg_div]
    linarith
  calc (1 + ‖x‖ ^ 2) ^ m * gaussKernel r x
      ≤ (1 + ‖x‖ ^ 2) ^ m * (Real.exp (-(β * ‖x‖ ^ 2)) * Real.exp (-(β * ‖x‖ ^ 2))) := by
        gcongr
    _ = ((1 + ‖x‖ ^ 2) ^ m * Real.exp (-(β * ‖x‖ ^ 2))) * Real.exp (-(β * ‖x‖ ^ 2)) := by ring
    _ ≤ (m.factorial * Real.exp β / β ^ m) * Real.exp (-(β * ‖x‖ ^ 2)) := by
        gcongr
        exact freqTail_poly_exp_le m hβ0 hu0
    _ = _ := by rw [freqTail_gaussKernel_two_mul R hR]

/-- **Pointwise absorption on the far region** `‖x‖ ≥ ρ`, uniformly in `0 < r ≤ R`:
`(1 + |x|²)ᵐ r⁻²ᵏ k_r(x) ≤ D e^{-ρ²/(4r²)} k_{4R}(x)`. -/
theorem freqTail_far_pointwise (m k : ℕ) {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) :
    ∃ D ≥ (0 : ℝ), ∀ r x, 0 < r → r ≤ R → ρ ≤ ‖x‖ →
      (1 + ‖x‖ ^ 2) ^ m / r ^ (2 * k) * gaussKernel r x ≤
        D * Real.exp (-ρ ^ 2 / 4 / r ^ 2) * gaussKernel (4 * R) x := by
  set β : ℝ := 3 / (32 * R ^ 2) with hβ
  set γ : ℝ := 1 / (32 * R ^ 2) with hγ
  have hβ0 : 0 < β := by positivity
  refine ⟨(8 / ρ ^ 2) ^ k * k.factorial * (m.factorial * Real.exp β / β ^ m), by positivity,
    fun r x hr hrR hx => ?_⟩
  have hu0 : 0 ≤ ‖x‖ ^ 2 := by positivity
  have hρu : ρ ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ hρ.le hx 2
  have hkr : gaussKernel r x ≤ Real.exp (-(3 * ρ ^ 2 / 8) / r ^ 2) *
      (Real.exp (-(β * ‖x‖ ^ 2)) * Real.exp (-(γ * ‖x‖ ^ 2))) := by
    rw [gaussKernel, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have hr2 : r ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hr.le hrR 2
    have hr0 : 0 < r ^ 2 := by positivity
    have h1 : 3 * ρ ^ 2 / 8 / r ^ 2 ≤ 3 * ‖x‖ ^ 2 / (8 * r ^ 2) := by
      rw [div_div]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h2 : β * ‖x‖ ^ 2 + γ * ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 / (8 * r ^ 2) := by
      rw [hβ, hγ, show 3 / (32 * R ^ 2) * ‖x‖ ^ 2 + 1 / (32 * R ^ 2) * ‖x‖ ^ 2 =
        ‖x‖ ^ 2 / (8 * R ^ 2) by field_simp; ring]
      exact div_le_div_of_nonneg_left hu0 (by positivity) (by nlinarith)
    have h3 : -‖x‖ ^ 2 / (2 * r ^ 2) =
        -(3 * ‖x‖ ^ 2 / (8 * r ^ 2)) - ‖x‖ ^ 2 / (8 * r ^ 2) := by
      field_simp
      ring
    rw [h3, neg_div]
    linarith
  calc (1 + ‖x‖ ^ 2) ^ m / r ^ (2 * k) * gaussKernel r x
      ≤ (1 + ‖x‖ ^ 2) ^ m / r ^ (2 * k) * (Real.exp (-(3 * ρ ^ 2 / 8) / r ^ 2) *
          (Real.exp (-(β * ‖x‖ ^ 2)) * Real.exp (-(γ * ‖x‖ ^ 2)))) := by gcongr
    _ = (1 / r ^ (2 * k) * Real.exp (-(3 * ρ ^ 2 / 8) / r ^ 2)) *
          ((1 + ‖x‖ ^ 2) ^ m * Real.exp (-(β * ‖x‖ ^ 2))) * Real.exp (-(γ * ‖x‖ ^ 2)) := by
        ring
    _ ≤ ((8 / ρ ^ 2) ^ k * k.factorial * Real.exp (-ρ ^ 2 / 4 / r ^ 2)) *
          (m.factorial * Real.exp β / β ^ m) * Real.exp (-(γ * ‖x‖ ^ 2)) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        exact mul_le_mul (freqTail_inv_pow_exp_le k hρ hr) (freqTail_poly_exp_le m hβ0 hu0)
          (by positivity) (by positivity)
    _ = _ := by rw [freqTail_gaussKernel_four_mul R hR, hγ]; ring

/-- Integrability of a continuous weight with a polynomial-Gaussian majorant against a lift. -/
theorem freqTail_integrable_mul_lift (L : Lattice) (c : Phys) (m : ℕ) {r A : ℝ} (hr : 0 < r)
    (hA : 0 ≤ A) {φ : Phys → ℝ} (hφ : Continuous φ)
    (hb : ∀ x, |φ x| ≤ A * (1 + ‖x‖ ^ 2) ^ m * gaussKernel r x) {u : Cell → ℝ}
    (hu : Integrable u μcell) :
    Integrable (fun x => φ x * L.lift u (c + x)) := by
  obtain ⟨P, hP0, hP⟩ := freqTail_poly_gauss_le m hr
  refine integrable_gauss_mul_lift L c (by positivity : (0 : ℝ) < 2 * r) (mul_nonneg hA hP0) hφ
    (fun x => ?_) hu
  calc |φ x| ≤ A * ((1 + ‖x‖ ^ 2) ^ m * gaussKernel r x) := by rw [← mul_assoc]; exact hb x
    _ ≤ A * (P * gaussKernel (2 * r) x) := mul_le_mul_of_nonneg_left (hP r x hr le_rfl) hA
    _ = _ := by ring

end Absorb

/-! ## 6. Far-region bounds for the ground ensemble -/

section Far

/-- The whole-space Gaussian average of `n + T` about any centre, in the tile masses. -/
theorem freqTail_integral_gauss_lift_le {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c : Phys) {s : ℝ} (hs : 0 < s) :
    ∫ x, gaussKernel s x *
        (Λ.supercell l hl).lift (fun y => E.rellichDensity y + E.rellichKinetic y) (c + x) ≤
      primitiveGaussConst Λ s * (M.q + E.cellKinetic) := by
  let F : Cell → ℝ≥0∞ := fun x => ‖E.column x‖ₑ ^ 2 + ∑ a : Fin 3, ‖E.columnGrad a x‖ₑ ^ 2
  have hmd : Measurable fun x => ‖E.column x‖ₑ ^ 2 := by
    have : (fun x => ‖E.column x‖ₑ ^ 2) = fun x => ENNReal.ofReal (E.rellichDensity x) :=
      funext fun x => (E.ofReal_rellichDensity x).symm
    rw [this]
    exact ENNReal.measurable_ofReal.comp E.measurable_rellichDensity
  have hF : Measurable F := hmd.add E.measurable_columnGrad_sq
  have hinv : PrimitiveInvariant Λ l hl F := by
    intro t ht g hg
    have h1 := E.primitiveInvariant_density t ht g hg
    have h2 := E.primitiveInvariant_kinetic t ht g hg
    beta_reduce at h1 h2
    have hm1 : Measurable fun x => g (x + t) * ‖E.column x‖ₑ ^ 2 :=
      (hg.comp (measurable_add_const t)).mul hmd
    have hm2 : Measurable fun x => g x * ‖E.column x‖ₑ ^ 2 := hg.mul hmd
    simp only [F, mul_add]
    rw [lintegral_add_left hm1, lintegral_add_left hm2, h1, h2]
  have hmass : ENNReal.ofReal (((l : ℝ) ^ 3)⁻¹) * ∫⁻ θ, F θ ∂cellMeasure (Λ.supercell l hl) =
      ENNReal.ofReal (M.q + E.cellKinetic) := by
    change ENNReal.ofReal (((l : ℝ) ^ 3)⁻¹) * ∫⁻ θ, (‖E.column θ‖ₑ ^ 2 +
      ∑ a : Fin 3, ‖E.columnGrad a θ‖ₑ ^ 2) ∂cellMeasure (Λ.supercell l hl) = _
    rw [lintegral_add_left hmd, mul_add, E.density_tile_mass,
      E.kinetic_tile_mass, ENNReal.ofReal_add (Nat.cast_nonneg _) E.cellKinetic_nonneg]
  have hbound := lintegral_gauss_lift_tile_le Λ l hl hF hinv c hs
  rw [hmass, ← ENNReal.ofReal_mul (primitiveGaussConst_nonneg Λ _)] at hbound
  have hρ : Measurable fun y => E.rellichDensity y + E.rellichKinetic y :=
    E.measurable_rellichDensity.add E.measurable_rellichKinetic
  have hmeas : Measurable fun x : Phys => gaussKernel s x *
      (Λ.supercell l hl).lift (fun y => E.rellichDensity y + E.rellichKinetic y) (c + x) :=
    (by unfold gaussKernel; fun_prop : Measurable fun x : Phys => gaussKernel s x).mul
      (hρ.comp ((measurable_liftId _).comp (measurable_const.add measurable_id)))
  have heq : ∫ x, gaussKernel s x *
        (Λ.supercell l hl).lift (fun y => E.rellichDensity y + E.rellichKinetic y) (c + x) =
      (∫⁻ x, ENNReal.ofReal (gaussKernel s x *
        (Λ.supercell l hl).lift (fun y => E.rellichDensity y + E.rellichKinetic y)
          (c + x))).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => mul_nonneg
      (gaussKernel_pos s x).le (add_nonneg (E.rellichDensity_nonneg _)
        (E.rellichKinetic_nonneg _))) hmeas.aestronglyMeasurable
  rw [heq]
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (primitiveGaussConst_nonneg Λ _)
    (add_nonneg (Nat.cast_nonneg _) E.cellKinetic_nonneg)) (le_trans (le_of_eq ?_) hbound)
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_mul (gaussKernel_pos s x).le]
  congr 1
  change ENNReal.ofReal (E.rellichDensity _ + E.rellichKinetic _) = F _
  rw [ENNReal.ofReal_add (E.rellichDensity_nonneg _) (E.rellichKinetic_nonneg _),
    E.ofReal_rellichDensity, E.ofReal_rellichKinetic]

/-- **Far-region bound.** A measurable function vanishing on `B_ρ` and dominated by
`A (1 + |x|²)ᵐ r⁻²ᵏ k_r(x) (n + T)(c + x)` is integrable, with integral at most
`A C e^{-ρ²/(4r²)} (q + K)`, uniformly in `0 < r ≤ R` and in the ensemble. -/
theorem freqTail_far (Λ : Lattice) {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) (m k : ℕ) :
    ∃ C ≥ (0 : ℝ),
      ∀ l (hl : 1 ≤ l) {M : NeutralMotif Λ} (E : GroundCell M l hl) (c : Phys) (r : ℝ),
        0 < r → r ≤ R → ∀ (A : ℝ) (h : Phys → ℝ), 0 ≤ A → AEStronglyMeasurable h →
        (∀ x, ‖x‖ < ρ → h x = 0) →
        (∀ x, |h x| ≤ A * (1 + ‖x‖ ^ 2) ^ m / r ^ (2 * k) * gaussKernel r x *
          (Λ.supercell l hl).lift (fun y => E.rellichDensity y + E.rellichKinetic y) (c + x)) →
        Integrable h ∧
          |∫ x, h x| ≤ A * C * Real.exp (-ρ ^ 2 / 4 / r ^ 2) * (M.q + E.cellKinetic) := by
  obtain ⟨D, hD0, hD⟩ := freqTail_far_pointwise m k hρ hR
  refine ⟨D * primitiveGaussConst Λ (4 * R), mul_nonneg hD0 (primitiveGaussConst_nonneg Λ _), ?_⟩
  intro l hl M E c r hr hrR A h hA hmeas hzero hbound
  have h4R : 0 < 4 * R := by positivity
  set G : Phys → ℝ := fun x => gaussKernel (4 * R) x *
    (Λ.supercell l hl).lift (fun y => E.rellichDensity y + E.rellichKinetic y) (c + x) with hG
  have hG0 : ∀ x, 0 ≤ G x := fun x => mul_nonneg (gaussKernel_pos _ x).le
    (add_nonneg (E.rellichDensity_nonneg _) (E.rellichKinetic_nonneg _))
  have hGi : Integrable G := E.integrable_gauss_lift_tail c h4R
  have hGb : ∫ x, G x ≤ primitiveGaussConst Λ (4 * R) * (M.q + E.cellKinetic) :=
    freqTail_integral_gauss_lift_le E c h4R
  set e : ℝ := Real.exp (-ρ ^ 2 / 4 / r ^ 2) with he
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have hpt : ∀ x, ‖h x‖ ≤ A * D * e * G x := by
    intro x
    by_cases hx : ‖x‖ < ρ
    · rw [hzero x hx, norm_zero]
      exact mul_nonneg (by positivity) (hG0 x)
    · rw [not_lt] at hx
      rw [Real.norm_eq_abs]
      refine (hbound x).trans ?_
      have h1 := hD r x hr hrR hx
      have hn : 0 ≤ (Λ.supercell l hl).lift (fun y => E.rellichDensity y + E.rellichKinetic y)
          (c + x) := add_nonneg (E.rellichDensity_nonneg _) (E.rellichKinetic_nonneg _)
      calc A * (1 + ‖x‖ ^ 2) ^ m / r ^ (2 * k) * gaussKernel r x *
            (Λ.supercell l hl).lift (fun y => E.rellichDensity y + E.rellichKinetic y) (c + x)
          = A * ((1 + ‖x‖ ^ 2) ^ m / r ^ (2 * k) * gaussKernel r x) *
            (Λ.supercell l hl).lift (fun y => E.rellichDensity y + E.rellichKinetic y) (c + x) := by
            ring
        _ ≤ A * (D * e * gaussKernel (4 * R) x) *
            (Λ.supercell l hl).lift (fun y => E.rellichDensity y + E.rellichKinetic y) (c + x) := by
            gcongr
        _ = A * D * e * G x := by rw [hG]; ring
  have hint : Integrable h := (hGi.const_mul (A * D * e)).mono' hmeas (ae_of_all _ hpt)
  refine ⟨hint, ?_⟩
  rw [← Real.norm_eq_abs]
  calc ‖∫ x, h x‖ ≤ ∫ x, A * D * e * G x :=
        norm_integral_le_of_norm_le (hGi.const_mul _) (ae_of_all _ hpt)
    _ = A * D * e * ∫ x, G x := integral_const_mul _ _
    _ ≤ A * D * e * (primitiveGaussConst Λ (4 * R) * (M.q + E.cellKinetic)) := by gcongr
    _ = A * (D * primitiveGaussConst Λ (4 * R)) * Real.exp (-ρ ^ 2 / 4 / r ^ 2) *
          (M.q + E.cellKinetic) := by rw [he]; ring

/-- The current is dominated by the density and the kinetic density:
`|J_a| = 2 |Re⟨F, ∂ₐF⟩| ≤ ‖F‖² + ‖∂ₐF‖² ≤ n + T`. -/
theorem freqTail_abs_rellichCurrent_le {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (a : Fin 3) (x : Cell) :
    |E.rellichCurrent a x| ≤ E.rellichDensity x + E.rellichKinetic x := by
  have h1 : |(inner ℂ (E.column x) (E.columnGrad a x)).re| ≤ ‖E.column x‖ * ‖E.columnGrad a x‖ :=
    (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
  have h2 : ‖E.columnGrad a x‖ ^ 2 ≤ E.rellichKinetic x :=
    Finset.single_le_sum (f := fun b => ‖E.columnGrad b x‖ ^ 2) (fun b _ => sq_nonneg _)
      (Finset.mem_univ a)
  change |2 * (inner ℂ (E.column x) (E.columnGrad a x)).re| ≤ ‖E.column x‖ ^ 2 + _
  rw [abs_mul, abs_two]
  nlinarith [sq_nonneg (‖E.column x‖ - ‖E.columnGrad a x‖)]

/-- The stress tensor `τ_ab = Re⟨∂ₐF, ∂_bF⟩` is dominated by the kinetic density. -/
theorem freqTail_abs_tensor_le {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (a b : Fin 3) (x : Cell) :
    |(inner ℂ (E.columnGrad a x) (E.columnGrad b x)).re| ≤ E.rellichKinetic x := by
  have h1 : |(inner ℂ (E.columnGrad a x) (E.columnGrad b x)).re| ≤
      ‖E.columnGrad a x‖ * ‖E.columnGrad b x‖ :=
    (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
  have ha : ‖E.columnGrad a x‖ ^ 2 ≤ E.rellichKinetic x :=
    Finset.single_le_sum (f := fun b => ‖E.columnGrad b x‖ ^ 2) (fun b _ => sq_nonneg _)
      (Finset.mem_univ a)
  have hb : ‖E.columnGrad b x‖ ^ 2 ≤ E.rellichKinetic x :=
    Finset.single_le_sum (f := fun b => ‖E.columnGrad b x‖ ^ 2) (fun b _ => sq_nonneg _)
      (Finset.mem_univ b)
  nlinarith [sq_nonneg (‖E.columnGrad a x‖ - ‖E.columnGrad b x‖)]

private theorem freqTail_integrable_μcell {L : Lattice} {f : Cell → ℝ}
    (hf : Integrable f (cellMeasure L)) : Integrable f μcell := by
  rw [cellMeasure, integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.2 (vol_pos L))
    ENNReal.ofReal_ne_top] at hf
  exact hf

/-- The Rellich identity in divergence form: the Fourier coefficients of `2T + 4S` are those of
`∑ₐ ∂ₐ J_a`. -/
private theorem freqTail_coeff_rellich {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (n : Fin 3 → ℤ) :
    coeff (fun θ => ((2 * E.rellichKinetic θ + 4 * E.rellichStress θ : ℝ) : ℂ)) n =
      ∑ a, Complex.I * ((Λ.supercell l hl).momentum 0 n a : ℂ) *
        coeff (fun θ => (E.rellichCurrent a θ : ℂ)) n := by
  refine (E.rellich_isLaplacian.2.2 n).trans ?_
  simp only [E.current_coeff, Lattice.lapSymbol, Lattice.kin, Fin.sum_univ_three]
  push_cast
  linear_combination (-(((Λ.supercell l hl).momentum 0 n 0 : ℂ) ^ 2 +
    ((Λ.supercell l hl).momentum 0 n 1 : ℂ) ^ 2 + ((Λ.supercell l hl).momentum 0 n 2 : ℂ) ^ 2) *
      coeff (fun θ => (E.rellichDensity θ : ℂ)) n) * Complex.I_sq

/-- A lifted cell function is the function of the projected point. -/
theorem freqTail_lift_eq {β : Type*} (L : Lattice) (f : Cell → β) (y : Phys) :
    L.lift f y = f (greenProjection L y) := by
  unfold greenProjection Lattice.lift
  rfl

/-- **Far-region bound for the stress.** For a smooth weight `ψ` vanishing on `B_ρ` whose values
and coordinate derivatives are dominated by `A (1 + |x|²)ᵐ r⁻²ᵏ k_r(x)`, the averages of
`T/2 + S` and of `S` against `ψ` are at most `A C e^{-ρ²/(4r²)} (q + K)`. The bound on `T/2 + S`
uses only the derivative majorant: `T/2 + S = ¼ Δn = ¼ ∑ₐ ∂ₐ J_a`, moved onto `ψ`. -/
theorem freqTail_far_stress (Λ : Lattice) {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) (m k : ℕ) :
    ∃ C ≥ (0 : ℝ),
      ∀ l (hl : 1 ≤ l) {M : NeutralMotif Λ} (E : GroundCell M l hl) (c : Phys) (r : ℝ),
        0 < r → r ≤ R → ∀ (A : ℝ) (ψ : Phys → ℝ), 0 ≤ A → ContDiff ℝ ∞ ψ →
        (∀ x, ‖x‖ < ρ → ψ x = 0) →
        (∀ x, |ψ x| ≤ A * (1 + ‖x‖ ^ 2) ^ m / r ^ (2 * k) * gaussKernel r x) →
        (∀ a x, |fderiv ℝ ψ x (EuclideanSpace.single a 1)| ≤
          A * (1 + ‖x‖ ^ 2) ^ m / r ^ (2 * k) * gaussKernel r x) →
        let S := Λ.supercell l hl
        Integrable (fun x => ψ x * E.rellichStress (greenProjection S (c + x))) ∧
        |∫ x, ψ x * (E.rellichKinetic (greenProjection S (c + x)) / 2 +
            E.rellichStress (greenProjection S (c + x)))| ≤
          A * C * Real.exp (-ρ ^ 2 / 4 / r ^ 2) * (M.q + E.cellKinetic) ∧
        |∫ x, ψ x * E.rellichStress (greenProjection S (c + x))| ≤
          A * C * Real.exp (-ρ ^ 2 / 4 / r ^ 2) * (M.q + E.cellKinetic) := by
  obtain ⟨C₀, hC₀, hfar⟩ := freqTail_far Λ hρ hR m k
  obtain ⟨P, hP0, hP⟩ := freqTail_poly_gauss_le m hR
  refine ⟨2 * C₀, by positivity, ?_⟩
  intro l hl M E c r hr hrR A ψ hA hψ hψ0 hψb hdψb S
  have h2R : 0 < 2 * R := by positivity
  have hB : 0 ≤ A * P / r ^ (2 * k) := by positivity
  have hmaj : ∀ x, A * (1 + ‖x‖ ^ 2) ^ m / r ^ (2 * k) * gaussKernel r x ≤
      A * P / r ^ (2 * k) * gaussKernel (2 * R) x := by
    intro x
    have := hP r x hr hrR
    calc A * (1 + ‖x‖ ^ 2) ^ m / r ^ (2 * k) * gaussKernel r x
        = A / r ^ (2 * k) * ((1 + ‖x‖ ^ 2) ^ m * gaussKernel r x) := by ring
      _ ≤ A / r ^ (2 * k) * (P * gaussKernel (2 * R) x) := by gcongr
      _ = _ := by ring
  have hT := freqTail_integrable_μcell E.integrable_rellichKinetic
  have hSt := freqTail_integrable_μcell E.integrable_rellichStress
  have hJ := fun a => freqTail_integrable_μcell (E.integrable_rellichCurrent a)
  have hg := E.rellich_isLaplacian.2.1
  have hcd : ∀ a, Continuous fun x => fderiv ℝ ψ x (EuclideanSpace.single a 1) := fun a =>
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hX0 : 0 ≤ A * C₀ * Real.exp (-ρ ^ 2 / 4 / r ^ 2) * (M.q + E.cellKinetic) :=
    mul_nonneg (by positivity) (add_nonneg (Nat.cast_nonneg _) E.cellKinetic_nonneg)
  have hdiv := freqTail_integral_lift_div S hψ h2R hB (fun x => (hψb x).trans (hmaj x))
    (fun a x => (hdψb a x).trans (hmaj x)) hg hJ (freqTail_coeff_rellich E) c
  have hcur : ∀ a, |∫ x, fderiv ℝ ψ x (EuclideanSpace.single a 1) *
      S.lift (E.rellichCurrent a) (c + x)| ≤
        A * C₀ * Real.exp (-ρ ^ 2 / 4 / r ^ 2) * (M.q + E.cellKinetic) := by
    intro a
    have hmeas : AEStronglyMeasurable (fun x => fderiv ℝ ψ x (EuclideanSpace.single a 1) *
        S.lift (E.rellichCurrent a) (c + x)) :=
      (integrable_gauss_mul_lift S c h2R hB (hcd a)
        (fun x => (hdψb a x).trans (hmaj x)) (hJ a)).aestronglyMeasurable
    have hz : ∀ x, ‖x‖ < ρ → fderiv ℝ ψ x (EuclideanSpace.single a 1) *
        S.lift (E.rellichCurrent a) (c + x) = 0 := by
      intro x hx
      rw [freqTail_fderiv_eq_zero_of_ball hψ0 hx, _root_.zero_apply, zero_mul]
    have hm : ∀ x, |fderiv ℝ ψ x (EuclideanSpace.single a 1) *
        S.lift (E.rellichCurrent a) (c + x)| ≤
        A * (1 + ‖x‖ ^ 2) ^ m / r ^ (2 * k) * gaussKernel r x *
          (Λ.supercell l hl).lift (fun y => E.rellichDensity y + E.rellichKinetic y) (c + x) := by
      intro x
      rw [abs_mul]
      exact mul_le_mul (hdψb a x)
        (freqTail_abs_rellichCurrent_le E a (greenProjection S (c + x))) (abs_nonneg _)
        ((abs_nonneg _).trans (hdψb a x))
    exact (hfar l hl E c r hr hrR A _ hA hmeas hz hm).2
  have hmeasT : AEStronglyMeasurable (fun x => ψ x * S.lift E.rellichKinetic (c + x)) :=
    (integrable_gauss_mul_lift S c h2R hB hψ.continuous (fun x => (hψb x).trans (hmaj x))
      hT).aestronglyMeasurable
  have hzT : ∀ x, ‖x‖ < ρ → ψ x * S.lift E.rellichKinetic (c + x) = 0 := by
    intro x hx
    rw [hψ0 x hx, zero_mul]
  have hmT : ∀ x, |ψ x * S.lift E.rellichKinetic (c + x)| ≤
      A * (1 + ‖x‖ ^ 2) ^ m / r ^ (2 * k) * gaussKernel r x *
        (Λ.supercell l hl).lift (fun y => E.rellichDensity y + E.rellichKinetic y) (c + x) := by
    intro x
    rw [abs_mul]
    refine mul_le_mul (hψb x) ?_ (abs_nonneg _) ((abs_nonneg _).trans (hψb x))
    change |E.rellichKinetic (greenProjection S (c + x))| ≤
      E.rellichDensity (greenProjection S (c + x)) + E.rellichKinetic (greenProjection S (c + x))
    rw [abs_of_nonneg (E.rellichKinetic_nonneg _)]
    linarith [E.rellichDensity_nonneg (greenProjection S (c + x))]
  have hkin := hfar l hl E c r hr hrR A _ hA hmeasT hzT hmT
  have hiSt := integrable_gauss_mul_lift S c h2R hB hψ.continuous
    (fun x => (hψb x).trans (hmaj x)) hSt
  simp only [freqTail_lift_eq] at hiSt hkin
  have hval : ∫ x, ψ x * (E.rellichKinetic (greenProjection S (c + x)) / 2 +
      E.rellichStress (greenProjection S (c + x))) =
      1 / 4 * ∫ x, ψ x * S.lift (fun x => 2 * E.rellichKinetic x + 4 * E.rellichStress x)
        (c + x) := by
    simp only [freqTail_lift_eq]
    rw [← integral_const_mul]
    congr 1
    funext x
    ring
  have hb1 : |∫ x, ψ x * (E.rellichKinetic (greenProjection S (c + x)) / 2 +
      E.rellichStress (greenProjection S (c + x)))| ≤
        3 / 4 * (A * C₀ * Real.exp (-ρ ^ 2 / 4 / r ^ 2) * (M.q + E.cellKinetic)) := by
    rw [hval, hdiv, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have h1 := Finset.abs_sum_le_sum_abs (fun a : Fin 3 => ∫ x, fderiv ℝ ψ x
      (EuclideanSpace.single a 1) * S.lift (E.rellichCurrent a) (c + x)) Finset.univ
    have h2 : ∑ a : Fin 3, |∫ x, fderiv ℝ ψ x (EuclideanSpace.single a 1) *
        S.lift (E.rellichCurrent a) (c + x)| ≤
        ∑ _a : Fin 3, A * C₀ * Real.exp (-ρ ^ 2 / 4 / r ^ 2) * (M.q + E.cellKinetic) :=
      Finset.sum_le_sum fun a _ => hcur a
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    push_cast at h2
    linarith
  have hsplit : ∫ x, ψ x * (E.rellichKinetic (greenProjection S (c + x)) / 2 +
      E.rellichStress (greenProjection S (c + x))) =
      1 / 2 * (∫ x, ψ x * E.rellichKinetic (greenProjection S (c + x))) +
        ∫ x, ψ x * E.rellichStress (greenProjection S (c + x)) := by
    rw [← integral_const_mul, ← integral_add (hkin.1.const_mul _) hiSt]
    congr 1
    funext x
    ring
  have hb2 := hkin.2
  have h2X : A * (2 * C₀) * Real.exp (-ρ ^ 2 / 4 / r ^ 2) * (M.q + E.cellKinetic) =
      2 * (A * C₀ * Real.exp (-ρ ^ 2 / 4 / r ^ 2) * (M.q + E.cellKinetic)) := by ring
  refine ⟨hiSt, hb1.trans ?_, ?_⟩
  · rw [h2X]
    linarith
  · have heq : ∫ x, ψ x * E.rellichStress (greenProjection S (c + x)) =
        (∫ x, ψ x * (E.rellichKinetic (greenProjection S (c + x)) / 2 +
          E.rellichStress (greenProjection S (c + x)))) -
          1 / 2 * (∫ x, ψ x * E.rellichKinetic (greenProjection S (c + x))) := by
      rw [hsplit]
      ring
    rw [heq]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), h2X]
    linarith

end Far

/-! ## 7. `frequency_derivative_lower` (2): the signed Gaussian tail of the stress -/

/-- **`frequency_derivative_lower` (2).** The stress average against the part `k_r (1 - χ₀(24x/a))` of the Gaussian
outside the chart cutoff is exponentially small, at the explicit rate `e^{-(a/48)²/(4r²)}`
(the cutoff is `1` on `B_{a/48}`). The weight vanishes on `B_{a/48}`, and
`freqTail_far_stress` applies with `m = k = 1`. No size threshold is needed (`L₀ = 0`), and the
separation hypothesis is not used. -/
theorem frequency_stress_tail :
    ∀ χ₀ : Phys → ℝ, ChartCutoff 1 χ₀ →
    ∀ {Λ : Lattice} {a : ℝ}, 0 < a → ∃ C₁ ≥ (0 : ℝ), ∃ L₀ : ℕ,
      ∀ l (hl : 1 ≤ l), L₀ ≤ l → ∀ {M : NeutralMotif Λ} (E : GroundCell M l hl) (c : Phys),
      ChartSeparated M c a → ∀ r : ℝ, 0 < r → r ≤ a →
        let S := Λ.supercell l hl
        let wt : Phys → ℝ := fun x => gaussKernel r x * χ₀ ((a / 24)⁻¹ • x)
        |∫ x, (gaussKernel r x - wt x) * E.rellichStress (greenProjection S (c + x))| ≤
          C₁ * Real.exp (-(a / 48) ^ 2 / 4 / r ^ 2) * (M.q + E.cellKinetic) := by
  intro χ₀ hχ₀ Λ a ha
  obtain ⟨B₁, hB₁0, hB₁⟩ := hχ₀.freqTail_exists_fderiv_bound
  obtain ⟨C, hC, hfs⟩ := freqTail_far_stress Λ (ρ := a / 48) (R := a) (by positivity) ha 1 1
  have hA : 0 ≤ 1 + 24 * a * B₁ + a ^ 2 := by positivity
  refine ⟨(1 + 24 * a * B₁ + a ^ 2) * C, mul_nonneg hA hC, 0, ?_⟩
  intro l hl _ M E c _ r hr hra
  show |∫ x, (gaussKernel r x - gaussKernel r x * χ₀ ((a / 24)⁻¹ • x)) *
      E.rellichStress (greenProjection (Λ.supercell l hl) (c + x))| ≤
    (1 + 24 * a * B₁ + a ^ 2) * C * Real.exp (-(a / 48) ^ 2 / 4 / r ^ 2) * (M.q + E.cellKinetic)
  have hfun : ∀ x, gaussKernel r x - gaussKernel r x * χ₀ ((a / 24)⁻¹ • x) =
      gaussKernel r x * (1 - χ₀ ((a / 24)⁻¹ • x)) := fun x => by ring
  simp only [hfun]
  have ht0 : 0 < (a / 24)⁻¹ := by positivity
  have hχd : Differentiable ℝ χ₀ := hχ₀.smooth.differentiable (by simp)
  have hηs : ContDiff ℝ ∞ fun y : Phys => 1 - χ₀ ((a / 24)⁻¹ • y) :=
    contDiff_const.sub (hχ₀.smooth.comp (contDiff_const_smul _))
  have hψs : ContDiff ℝ ∞ fun x => gaussKernel r x * (1 - χ₀ ((a / 24)⁻¹ • x)) :=
    (freqTail_contDiff_gaussKernel r).mul hηs
  have hη01 : ∀ x, 0 ≤ 1 - χ₀ ((a / 24)⁻¹ • x) ∧ 1 - χ₀ ((a / 24)⁻¹ • x) ≤ 1 := fun x =>
    ⟨by linarith [hχ₀.freqTail_le_one zero_le_one ((a / 24)⁻¹ • x)],
      by linarith [hχ₀.freqTail_nonneg ((a / 24)⁻¹ • x)]⟩
  have hψ0 : ∀ x, ‖x‖ < a / 48 → gaussKernel r x * (1 - χ₀ ((a / 24)⁻¹ • x)) = 0 := by
    intro x hx
    have h1 : χ₀ ((a / 24)⁻¹ • x) = 1 := by
      apply hχ₀.one
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0, inv_div, div_mul_eq_mul_div,
        div_le_iff₀ ha]
      linarith
    rw [h1, sub_self, mul_zero]
  have hrpos : 0 < r ^ 2 := by positivity
  have hr2 : r ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hr.le hra 2
  have hψb : ∀ x, |gaussKernel r x * (1 - χ₀ ((a / 24)⁻¹ • x))| ≤
      (1 + 24 * a * B₁ + a ^ 2) * (1 + ‖x‖ ^ 2) ^ 1 / r ^ (2 * 1) * gaussKernel r x := by
    intro x
    rw [pow_one, Nat.mul_one]
    have hk := gaussKernel_pos r x
    have h1 : |gaussKernel r x * (1 - χ₀ ((a / 24)⁻¹ • x))| ≤ gaussKernel r x := by
      rw [abs_mul, abs_of_pos hk, abs_of_nonneg (hη01 x).1]
      exact mul_le_of_le_one_right hk.le (hη01 x).2
    have h2 : 1 ≤ (1 + 24 * a * B₁ + a ^ 2) * (1 + ‖x‖ ^ 2) / r ^ 2 := by
      rw [le_div_iff₀ hrpos, one_mul]
      have h3 : 0 ≤ (1 + 24 * a * B₁ + a ^ 2) * ‖x‖ ^ 2 := mul_nonneg hA (sq_nonneg _)
      have h4 : 0 ≤ 24 * a * B₁ := by positivity
      nlinarith
    exact h1.trans (le_mul_of_one_le_left hk.le h2)
  have hdψb : ∀ i x, |fderiv ℝ (fun x => gaussKernel r x * (1 - χ₀ ((a / 24)⁻¹ • x))) x
      (EuclideanSpace.single i 1)| ≤
      (1 + 24 * a * B₁ + a ^ 2) * (1 + ‖x‖ ^ 2) ^ 1 / r ^ (2 * 1) * gaussKernel r x := by
    intro i x
    rw [pow_one, Nat.mul_one]
    have hk := gaussKernel_pos r x
    have hkd : DifferentiableAt ℝ (gaussKernel r) x :=
      (freqTail_contDiff_gaussKernel r).differentiable (by simp) x
    have hηd : DifferentiableAt ℝ (fun y : Phys => 1 - χ₀ ((a / 24)⁻¹ • y)) x :=
      hηs.differentiable (by simp) x
    have hd : fderiv ℝ (fun x => gaussKernel r x * (1 - χ₀ ((a / 24)⁻¹ • x))) x
        (EuclideanSpace.single i 1) =
        gaussKernel r x * -((a / 24)⁻¹ * fderiv ℝ χ₀ ((a / 24)⁻¹ • x) (EuclideanSpace.single i 1))
          + (1 - χ₀ ((a / 24)⁻¹ • x)) * gaussGrad (EuclideanSpace.single i 1) r x := by
      change fderiv ℝ (gaussKernel r * fun y : Phys => 1 - χ₀ ((a / 24)⁻¹ • y)) x _ = _
      rw [fderiv_mul hkd hηd, _root_.add_apply, _root_.smul_apply,
        _root_.smul_apply, smul_eq_mul, smul_eq_mul, freqTail_fderiv_gaussKernel,
        fderiv_const_sub, _root_.neg_apply, freqTail_fderiv_scaled hχd]
    have hχb : |fderiv ℝ χ₀ ((a / 24)⁻¹ • x) (EuclideanSpace.single i 1)| ≤ B₁ := by
      rw [← Real.norm_eq_abs]
      refine ((fderiv ℝ χ₀ ((a / 24)⁻¹ • x)).le_opNorm _).trans ?_
      rw [PiLp.norm_single, norm_one, mul_one]
      exact hB₁ _
    have hgg : |gaussGrad (EuclideanSpace.single i 1) r x| ≤ ‖x‖ / r ^ 2 * gaussKernel r x := by
      rw [gaussGrad, abs_mul, abs_neg, abs_div, abs_of_pos hrpos, abs_of_pos hk]
      gcongr
      calc |⟪EuclideanSpace.single i (1 : ℝ), x⟫_ℝ| ≤ ‖EuclideanSpace.single i (1 : ℝ)‖ * ‖x‖ :=
            abs_real_inner_le_norm _ _
        _ = ‖x‖ := by rw [PiLp.norm_single, norm_one, one_mul]
    have htr : (a / 24)⁻¹ * r ^ 2 ≤ 24 * a := by
      rw [inv_div, div_mul_eq_mul_div, div_le_iff₀ ha]
      nlinarith
    have hX := norm_le_one_add_sq x
    have hstep : |fderiv ℝ (fun x => gaussKernel r x * (1 - χ₀ ((a / 24)⁻¹ • x))) x
        (EuclideanSpace.single i 1)| ≤
        ((a / 24)⁻¹ * B₁ + ‖x‖ / r ^ 2) * gaussKernel r x := by
      rw [hd]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_neg, abs_mul, abs_of_pos hk, abs_of_pos ht0,
        abs_of_nonneg (hη01 x).1]
      have e1 : gaussKernel r x * ((a / 24)⁻¹ *
          |fderiv ℝ χ₀ ((a / 24)⁻¹ • x) (EuclideanSpace.single i 1)|) ≤
          gaussKernel r x * ((a / 24)⁻¹ * B₁) := by gcongr
      have e2 : (1 - χ₀ ((a / 24)⁻¹ • x)) * |gaussGrad (EuclideanSpace.single i 1) r x| ≤
          ‖x‖ / r ^ 2 * gaussKernel r x :=
        (mul_le_of_le_one_left (abs_nonneg _) (hη01 x).2).trans hgg
      nlinarith
    refine hstep.trans (mul_le_mul_of_nonneg_right ?_ hk.le)
    rw [← sub_nonneg]
    have hrw : (1 + 24 * a * B₁ + a ^ 2) * (1 + ‖x‖ ^ 2) / r ^ 2 -
        ((a / 24)⁻¹ * B₁ + ‖x‖ / r ^ 2) =
        ((1 + 24 * a * B₁ + a ^ 2) * (1 + ‖x‖ ^ 2) - (a / 24)⁻¹ * r ^ 2 * B₁ - ‖x‖) / r ^ 2 := by
      field_simp
      ring
    rw [hrw]
    apply div_nonneg _ hrpos.le
    have f1 : (a / 24)⁻¹ * r ^ 2 * B₁ ≤ 24 * a * B₁ := mul_le_mul_of_nonneg_right htr hB₁0
    have f2 : 0 ≤ 24 * a * B₁ * ‖x‖ ^ 2 := by positivity
    have f3 : 0 ≤ a ^ 2 * (1 + ‖x‖ ^ 2) := by positivity
    nlinarith
  exact (hfs l hl E c r hr hra (1 + 24 * a * B₁ + a ^ 2) _ hA hψs hψ0 hψb hdψb).2.2

end ThermalCrystals.Ground
