import ThermalCrystals.Defs
import ThermalCrystals.Ground.TaggedCurry

/-!
# The one-dimensional radial Hardy inequality for weak derivatives

Radial step of the angular Hardy inequality (AH).
For `a, b : ℝ → H` with `∫₀^∞ ‖a‖² dr < ∞`, `∫₀^∞ r² ‖b‖² dr < ∞` and `a' = b` weakly on `(0, ∞)`:

  `∫₀^∞ ‖a(r)‖² dr ≤ 4 ∫₀^∞ r² ‖b(r)‖² dr`   (`radial_hardy`).

Proof: the tail integral `T b (r) = ∫_r^∞ b` satisfies the dual Hardy inequality
`∫₀^∞ ‖T b‖² ≤ 4 ∫₀^∞ r² ‖b‖²` (Cauchy–Schwarz with weights `s^{±3/4}` and Tonelli,
`lintegral_tail_sq_le`); `(T b)' = -b` weakly, so `a + T b` has zero weak derivative on `(0, ∞)`
and is constant there (du Bois-Reymond, `ae_eq_const_of_weakDeriv_zero`); the constant is square
integrable on `(0, ∞)`, hence zero, and `a = -T b`.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace ThermalCrystals.Ground

/-! ## Cauchy–Schwarz and two power integrals -/

/-- Cauchy–Schwarz for lower Lebesgue integrals. -/
theorem lintegral_cauchySchwarz_sq {α : Type*} [MeasurableSpace α] (μ : Measure α) {f g : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    (∫⁻ x, f x * g x ∂μ) ^ 2 ≤ (∫⁻ x, f x ^ 2 ∂μ) * ∫⁻ x, g x ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf hg
  have e (u : α → ℝ≥0∞) : (fun x => u x ^ (2 : ℝ)) = fun x => u x ^ 2 := by
    funext x
    exact ENNReal.rpow_two (u x)
  simp only [Pi.mul_apply, e] at h
  calc (∫⁻ x, f x * g x ∂μ) ^ 2
      ≤ ((∫⁻ x, f x ^ 2 ∂μ) ^ (1 / (2 : ℝ)) * (∫⁻ x, g x ^ 2 ∂μ) ^ (1 / (2 : ℝ))) ^ 2 :=
        pow_le_pow_left₀ zero_le h 2
    _ = (∫⁻ x, f x ^ 2 ∂μ) * ∫⁻ x, g x ^ 2 ∂μ := by
        rw [mul_pow, ← ENNReal.rpow_two, ← ENNReal.rpow_two, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        norm_num

theorem lintegral_Ioi_rpow_neg_three_halves {r : ℝ} (hr : 0 < r) :
    ∫⁻ s in Ioi r, ENNReal.ofReal (s ^ (-(3 / 2 : ℝ))) = ENNReal.ofReal (2 * r ^ (-(1 / 2 : ℝ))) := by
  have hint : IntegrableOn (fun s : ℝ => s ^ (-(3 / 2 : ℝ))) (Ioi r) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hr
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => Real.rpow_nonneg (hr.trans hs).le _),
    integral_Ioi_rpow_of_lt (by norm_num) hr]
  congr 1
  norm_num
  ring

theorem lintegral_Ioc_rpow_neg_half {s : ℝ} (hs : 0 < s) :
    ∫⁻ r in Ioc 0 s, ENNReal.ofReal (r ^ (-(1 / 2 : ℝ))) = ENNReal.ofReal (2 * s ^ (1 / 2 : ℝ)) := by
  have hii : IntervalIntegrable (fun r : ℝ => r ^ (-(1 / 2 : ℝ))) volume 0 s :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hint : IntegrableOn (fun r : ℝ => r ^ (-(1 / 2 : ℝ))) (Ioc 0 s) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le).1 hii
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_mem measurableSet_Ioc).mono fun r hr => Real.rpow_nonneg hr.1.le _),
    ← intervalIntegral.integral_of_le hs.le, integral_rpow (Or.inl (by norm_num))]
  congr 1
  rw [Real.zero_rpow (by norm_num)]
  norm_num
  ring

/-! ## The dual Hardy inequality for the tail integral -/

/-- **Dual Hardy inequality.** For measurable `β ≥ 0`,
`∫₀^∞ (∫_r^∞ β)² dr ≤ 4 ∫₀^∞ s² β(s)² ds`. -/
theorem lintegral_tail_sq_le {β : ℝ → ℝ≥0∞} (hβ : Measurable β) :
    ∫⁻ r in Ioi 0, (∫⁻ s in Ioi r, β s) ^ 2 ≤
      4 * ∫⁻ s in Ioi 0, ENNReal.ofReal (s ^ 2) * β s ^ 2 := by
  set F : ℝ → ℝ → ℝ≥0∞ := fun r s =>
    ENNReal.ofReal (2 * r ^ (-(1 / 2 : ℝ))) * (ENNReal.ofReal (s ^ (3 / 2 : ℝ)) * β s ^ 2)
  -- pointwise Cauchy–Schwarz
  have hpt (r : ℝ) (hr : 0 < r) :
      (∫⁻ s in Ioi r, β s) ^ 2 ≤ ∫⁻ s in Ioi r, F r s := by
    have hsplit : ∫⁻ s in Ioi r, β s = ∫⁻ s in Ioi r,
        (ENNReal.ofReal (s ^ (3 / 4 : ℝ)) * β s) * ENNReal.ofReal (s ^ (-(3 / 4 : ℝ))) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      have hs0 : 0 < s := hr.trans hs
      rw [mul_comm, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hs0.le _),
        ← Real.rpow_add hs0]
      norm_num
    rw [hsplit]
    refine (lintegral_cauchySchwarz_sq _ ?_ ?_).trans ?_
    · exact ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul hβ).aemeasurable
    · exact (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).aemeasurable
    have e1 : ∫⁻ s in Ioi r, (ENNReal.ofReal (s ^ (3 / 4 : ℝ)) * β s) ^ 2 =
        ∫⁻ s in Ioi r, ENNReal.ofReal (s ^ (3 / 2 : ℝ)) * β s ^ 2 := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      have hs0 : 0 < s := hr.trans hs
      rw [mul_pow, ← ENNReal.ofReal_pow (Real.rpow_nonneg hs0.le _), ← Real.rpow_natCast,
        ← Real.rpow_mul hs0.le]
      norm_num
    have e2 : ∫⁻ s in Ioi r, ENNReal.ofReal (s ^ (-(3 / 4 : ℝ))) ^ 2 =
        ∫⁻ s in Ioi r, ENNReal.ofReal (s ^ (-(3 / 2 : ℝ))) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      have hs0 : 0 < s := hr.trans hs
      rw [← ENNReal.ofReal_pow (Real.rpow_nonneg hs0.le _), ← Real.rpow_natCast,
        ← Real.rpow_mul hs0.le]
      norm_num
    rw [e1, e2, lintegral_Ioi_rpow_neg_three_halves hr, mul_comm, ← lintegral_const_mul]
    exact ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
      (hβ.pow_const 2))
  -- Tonelli
  set G : ℝ → ℝ → ℝ≥0∞ := fun r s => {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2}.indicator
    (fun p => F p.1 p.2) (r, s)
  have hGm : Measurable (Function.uncurry G) := by
    refine Measurable.indicator ?_ (((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_snd) :
        MeasurableSet ({p : ℝ × ℝ | 0 < p.1} ∩ {p | p.1 < p.2})))
    exact (ENNReal.measurable_ofReal.comp (measurable_const.mul
      (measurable_fst.pow_const _))).mul ((ENNReal.measurable_ofReal.comp
        (measurable_snd.pow_const _)).mul ((hβ.comp measurable_snd).pow_const 2))
  have hL : ∫⁻ r in Ioi 0, ∫⁻ s in Ioi r, F r s = ∫⁻ r, ∫⁻ s, G r s := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun r => ?_
    by_cases hr : 0 < r
    · rw [indicator_of_mem hr, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun s => ?_
      by_cases hs : r < s
      · simp [G, indicator, hr, hs]
      · simp [G, indicator, hr, hs]
    · rw [indicator_of_notMem hr]
      simp [G, indicator, hr]
  have hmF : Measurable fun r : ℝ => ENNReal.ofReal (2 * r ^ (-(1 / 2 : ℝ))) := by fun_prop
  have hR (s : ℝ) : ∫⁻ r, G r s =
      (Ioi (0 : ℝ)).indicator (fun s => 4 * (ENNReal.ofReal (s ^ 2) * β s ^ 2)) s := by
    by_cases hs : 0 < s
    · rw [indicator_of_mem hs]
      have hG : (fun r => G r s) = (Ioo 0 s).indicator (fun r =>
          ENNReal.ofReal (2 * r ^ (-(1 / 2 : ℝ))) * (ENNReal.ofReal (s ^ (3 / 2 : ℝ)) * β s ^ 2)) := by
        funext r
        simp only [G, F, indicator, mem_ofPred_eq, mem_Ioo]
      have h2 : ∫⁻ r in Ioc 0 s, ENNReal.ofReal (2 * r ^ (-(1 / 2 : ℝ))) =
          ENNReal.ofReal (4 * s ^ (1 / 2 : ℝ)) := by
        simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        rw [lintegral_const_mul _ (by fun_prop), lintegral_Ioc_rpow_neg_half hs, ← ENNReal.ofReal_mul (by norm_num)]
        ring_nf
      rw [hG, lintegral_indicator measurableSet_Ioo, lintegral_mul_const _ hmF,
        setLIntegral_congr Ioo_ae_eq_Ioc, h2, ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity)]
      have e : 4 * s ^ (1 / 2 : ℝ) * s ^ (3 / 2 : ℝ) = 4 * s ^ 2 := by
        rw [mul_assoc, ← Real.rpow_add hs]
        norm_num
      rw [e, ENNReal.ofReal_mul (by norm_num), mul_assoc]
      norm_num
    · rw [indicator_of_notMem hs]
      refine lintegral_eq_zero_iff' ?_ |>.2 ?_
      · exact (hGm.comp (measurable_id.prodMk measurable_const)).aemeasurable
      · refine ae_of_all _ fun r => ?_
        simp only [G, indicator, mem_ofPred_eq, Pi.zero_apply]
        split_ifs with h
        · exact absurd (h.1.trans h.2) hs
        · rfl
  calc ∫⁻ r in Ioi 0, (∫⁻ s in Ioi r, β s) ^ 2
      ≤ ∫⁻ r in Ioi 0, ∫⁻ s in Ioi r, F r s := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        exact hpt r hr
    _ = ∫⁻ s, ∫⁻ r, G r s := by
        rw [hL, lintegral_lintegral_swap hGm.aemeasurable]
    _ = 4 * ∫⁻ s in Ioi 0, ENNReal.ofReal (s ^ 2) * β s ^ 2 := by
        simp_rw [hR]
        rw [lintegral_indicator measurableSet_Ioi, lintegral_const_mul]
        exact (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)).mul (hβ.pow_const 2)

/-! ## Test functions on the half-line -/

/-- A compact subset of `(0, ∞)` lies in some `[δ, R]` with `δ > 0`. -/
theorem exists_Icc_of_compact_Ioi {K : Set ℝ} (hK : IsCompact K) (hsub : K ⊆ Ioi 0) :
    ∃ δ R : ℝ, 0 < δ ∧ K ⊆ Icc δ R := by
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_cthickening_subset_open isOpen_Ioi hsub
  obtain ⟨R, hR⟩ := hK.isBounded.bddAbove
  refine ⟨δ, R, hδ, fun x hx => ⟨?_, hR hx⟩⟩
  have hm : x - δ ∈ Metric.cthickening δ K :=
    Metric.mem_cthickening_of_dist_le (x - δ) x δ K hx (by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ])
  have := hδK hm
  simp only [mem_Ioi] at this
  linarith

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem integrable_test_smul {u : ℝ → H} (hu : LocallyIntegrable u (volume.restrict (Ioi 0)))
    {θ : ℝ → ℝ} (hθ : Continuous θ) (hcs : HasCompactSupport θ) (hsub : tsupport θ ⊆ Ioi 0) :
    Integrable (fun r => θ r • u r) := by
  have h1 : Integrable (fun r => θ r • u r) (volume.restrict (Ioi 0)) :=
    hu.integrable_smul_left_of_hasCompactSupport hθ hcs
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero h1 fun r hr => ?_
  have : θ r = 0 := image_eq_zero_of_notMem_tsupport fun h => hr (hsub h)
  simp [this]

theorem integrable_deriv_test_smul {u : ℝ → H}
    (hu : LocallyIntegrable u (volume.restrict (Ioi 0))) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hcs : HasCompactSupport ψ) (hsub : tsupport ψ ⊆ Ioi 0) :
    Integrable (fun r => deriv ψ r • u r) :=
  integrable_test_smul hu (hψ.continuous_deriv (by simp)) hcs.deriv
    (tsupport_deriv_subset.trans hsub)

/-- **du Bois-Reymond.** A locally integrable function on `(0, ∞)` with zero weak derivative is
almost everywhere constant there. -/
theorem ae_eq_const_of_weakDeriv_zero [CompleteSpace H] {u : ℝ → H}
    (hu : LocallyIntegrable u (volume.restrict (Ioi 0)))
    (h : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioi 0 →
      ∫ r, deriv ψ r • u r = 0) :
    ∃ c : H, ∀ᵐ r, r ∈ Ioi (0 : ℝ) → u r = c := by
  -- a normalized bump in `(0, ∞)`
  let B : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  set ψ₀ : ℝ → ℝ := B.normed volume
  have hψ₀ : ContDiff ℝ ∞ ψ₀ := B.contDiff_normed
  have hψ₀c : HasCompactSupport ψ₀ := B.hasCompactSupport_normed
  have hψ₀s : tsupport ψ₀ ⊆ Ioi 0 := by
    rw [B.tsupport_normed_eq]
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq] at hx
    simp only [mem_Ioi]
    have : |x - 1| ≤ 1 / 2 := hx
    linarith [neg_abs_le (x - 1)]
  have hψ₀i : ∫ r, ψ₀ r = 1 := B.integral_normed
  set c : H := ∫ r, ψ₀ r • u r
  refine ⟨c, ?_⟩
  have hU : LocallyIntegrableOn (fun r => u r - c) (Ioi 0) volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hu.sub (locallyIntegrable_const c))
  have key := isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero hU ?_
  · filter_upwards [key] with r hr hr0
    exact sub_eq_zero.1 (hr hr0)
  intro θ hθ hθc hθs
  set m : ℝ := ∫ r, θ r
  set hfun : ℝ → ℝ := fun r => θ r - m * ψ₀ r
  have hhc : Continuous hfun := hθ.continuous.sub (continuous_const.mul hψ₀.continuous)
  set χ : ℝ → ℝ := fun r => ∫ t in (0 : ℝ)..r, hfun t
  have hχd (r : ℝ) : HasDerivAt χ (hfun r) r := (hhc.integral_hasStrictDerivAt 0 r).hasDerivAt
  have hχderiv : deriv χ = hfun := funext fun r => (hχd r).deriv
  have hχ : ContDiff ℝ ∞ χ := by
    rw [contDiff_infty_iff_deriv, hχderiv]
    exact ⟨fun r => (hχd r).differentiableAt, hθ.sub (contDiff_const.mul hψ₀)⟩
  -- supports
  obtain ⟨δ₁, R₁, hδ₁, h1⟩ := exists_Icc_of_compact_Ioi hθc hθs
  obtain ⟨δ₂, R₂, hδ₂, h2⟩ := exists_Icc_of_compact_Ioi hψ₀c hψ₀s
  set δ := min δ₁ δ₂
  set R := max R₁ R₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hsupp : Function.support hfun ⊆ Icc δ R := by
    intro x hx
    by_contra hxn
    apply hx
    have hθx : θ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hxn
      ⟨(min_le_left _ _).trans (h1 h).1, (h1 h).2.trans (le_max_left _ _)⟩
    have hψx : ψ₀ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hxn
      ⟨(min_le_right _ _).trans (h2 h).1, (h2 h).2.trans (le_max_right _ _)⟩
    simp [hfun, hθx, hψx]
  have hzero : ∀ x, x ∉ Icc δ R → hfun x = 0 := fun x hx =>
    Function.notMem_support.1 fun h => hx (hsupp h)
  have hθi : Integrable θ := hθ.continuous.integrable_of_hasCompactSupport hθc
  have hψ₀int : Integrable ψ₀ := B.integrable_normed
  have hχ0 : ∀ r, r ∉ Icc δ R → χ r = 0 := by
    intro r hr
    by_cases hrδ : r < δ
    · show ∫ t in (0 : ℝ)..r, hfun t = 0
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => hzero t fun htm => ?_]
      · simp
      rcases le_total 0 r with h0 | h0
      · rw [uIcc_of_le h0] at ht
        linarith [ht.2, htm.1]
      · rw [uIcc_of_ge h0] at ht
        linarith [ht.2, htm.1]
    · have hrR : R < r := by
        simp only [mem_Icc, not_and_or, not_le] at hr
        rcases hr with h | h
        · exact absurd h hrδ
        · exact h
      show ∫ t in (0 : ℝ)..r, hfun t = 0
      rw [intervalIntegral.integral_eq_integral_of_support_subset
        (hsupp.trans fun t ht => ⟨hδ.trans_le ht.1, ht.2.trans hrR.le⟩)]
      simp only [hfun]
      rw [integral_sub hθi (hψ₀int.const_mul m), integral_const_mul, hψ₀i]
      ring
  have hχc : HasCompactSupport χ := HasCompactSupport.intro isCompact_Icc hχ0
  have hχs : tsupport χ ⊆ Ioi 0 := by
    have hc : tsupport χ ⊆ Icc δ R := closure_minimal (fun r hr => by
      by_contra h
      exact hr (hχ0 r h)) isClosed_Icc
    exact hc.trans fun r hr => hδ.trans_le hr.1
  have hz := h χ hχ hχc hχs
  rw [hχderiv] at hz
  have hθu := integrable_test_smul hu hθ.continuous hθc hθs
  have hψu := integrable_test_smul hu hψ₀.continuous hψ₀c hψ₀s
  have e1 : (fun r => hfun r • u r) = fun r => θ r • u r - m • (ψ₀ r • u r) := by
    funext r
    simp only [hfun, sub_smul, mul_smul]
  have hψu' : Integrable (fun r => m • (ψ₀ r • u r)) := hψu.smul m
  rw [e1, integral_sub hθu hψu', integral_smul] at hz
  simp only [smul_sub]
  rw [integral_sub hθu (hθi.smul_const c), integral_smul_const]
  exact hz

/-! ## The tail integral -/

/-- The tail integral `T b (r) = ∫_r^∞ b`. -/
def tailInt (b : ℝ → H) (r : ℝ) : H := ∫ s in Ioi r, b s

omit [NormedSpace ℝ H] in
/-- `∫_ε^∞ ‖b‖ < ∞` whenever `∫₀^∞ r² ‖b‖² < ∞` and `ε > 0`. -/
theorem integrableOn_Ioi_of_weighted {b : ℝ → H} (hb : StronglyMeasurable b)
    (hb2 : ∫⁻ r in Ioi 0, ENNReal.ofReal (r ^ 2) * ‖b r‖ₑ ^ 2 < ⊤) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn b (Ioi ε) := by
  refine ⟨hb.aestronglyMeasurable, ?_⟩
  show ∫⁻ s in Ioi ε, ‖b s‖ₑ < ⊤
  have hsplit : ∫⁻ s in Ioi ε, ‖b s‖ₑ =
      ∫⁻ s in Ioi ε, (ENNReal.ofReal s * ‖b s‖ₑ) * ENNReal.ofReal s⁻¹ := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs0 : 0 < s := hε.trans hs
    rw [mul_comm, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hs0.le),
      inv_mul_cancel₀ hs0.ne', ENNReal.ofReal_one, one_mul]
  have h1 : ∫⁻ s in Ioi ε, (ENNReal.ofReal s * ‖b s‖ₑ) ^ 2 < ⊤ := by
    refine lt_of_le_of_lt ?_ hb2
    refine (lintegral_mono_set (Ioi_subset_Ioi hε.le)).trans (le_of_eq ?_)
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    rw [mul_pow, ← ENNReal.ofReal_pow (le_of_lt hs)]
  have h2 : ∫⁻ s in Ioi ε, ENNReal.ofReal s⁻¹ ^ 2 < ⊤ := by
    have hi := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hε).hasFiniteIntegral
    refine lt_of_eq_of_lt ?_ hi
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs0 : 0 < s := hε.trans hs
    rw [← ENNReal.ofReal_pow (inv_nonneg.2 hs0.le), Real.eNorm_of_nonneg (Real.rpow_nonneg hs0.le _),
      Real.rpow_neg hs0.le, inv_pow]
    norm_num
  have hcs := lintegral_cauchySchwarz_sq (volume.restrict (Ioi ε))
    (f := fun s => ENNReal.ofReal s * ‖b s‖ₑ) (g := fun s => ENNReal.ofReal s⁻¹)
    (ENNReal.measurable_ofReal.mul hb.eNorm).aemeasurable
    (ENNReal.measurable_ofReal.comp measurable_inv).aemeasurable
  rw [← hsplit] at hcs
  have hsq : (∫⁻ s in Ioi ε, ‖b s‖ₑ) ^ 2 < ⊤ :=
    lt_of_le_of_lt hcs (ENNReal.mul_lt_top h1 h2)
  rw [lt_top_iff_ne_top] at hsq ⊢
  intro h
  rw [h] at hsq
  exact hsq (by simp)

theorem stronglyMeasurable_tailInt [CompleteSpace H] {b : ℝ → H} (hb : StronglyMeasurable b) :
    AEStronglyMeasurable (tailInt b) := by
  have hF : AEStronglyMeasurable (fun p : ℝ × ℝ => {q : ℝ × ℝ | q.1 < q.2}.indicator
      (fun q => b q.2) p) (volume.prod volume) :=
    ((hb.comp_measurable measurable_snd).indicator
      (measurableSet_lt measurable_fst measurable_snd)).aestronglyMeasurable
  refine hF.integral_prod_right'.congr (ae_of_all _ fun r => ?_)
  simp only [tailInt]
  rw [← integral_indicator measurableSet_Ioi]
  rfl

theorem enorm_tailInt_le (b : ℝ → H) (r : ℝ) :
    ‖tailInt b r‖ₑ ≤ ∫⁻ s in Ioi r, ‖b s‖ₑ :=
  eNorm_integral_le_lintegral_eNorm _

/-- `T b` obeys the dual Hardy bound. -/
theorem lintegral_tailInt_sq_le {b : ℝ → H} (hb : StronglyMeasurable b) :
    ∫⁻ r in Ioi 0, ‖tailInt b r‖ₑ ^ 2 ≤ 4 * ∫⁻ r in Ioi 0, ENNReal.ofReal (r ^ 2) * ‖b r‖ₑ ^ 2 :=
  (lintegral_mono fun r => pow_le_pow_left₀ zero_le (enorm_tailInt_le b r) 2).trans
    (lintegral_tail_sq_le hb.eNorm)

/-- `(T b)' = -b` weakly on `(0, ∞)`. -/
theorem integral_deriv_smul_tailInt [CompleteSpace H] {b : ℝ → H} (hb : StronglyMeasurable b)
    (hb2 : ∫⁻ r in Ioi 0, ENNReal.ofReal (r ^ 2) * ‖b r‖ₑ ^ 2 < ⊤)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcs : HasCompactSupport ψ) (hsub : tsupport ψ ⊆ Ioi 0) :
    ∫ r, deriv ψ r • tailInt b r = ∫ r, ψ r • b r := by
  obtain ⟨δ, R, hδ, hK⟩ := exists_Icc_of_compact_Ioi hcs hsub
  have hbi := integrableOn_Ioi_of_weighted hb hb2 hδ
  have hdc : Continuous (deriv ψ) := hψ.continuous_deriv (by simp)
  have hdi : Integrable (deriv ψ) := hdc.integrable_of_hasCompactSupport hcs.deriv
  set K : ℝ × ℝ → H := {q : ℝ × ℝ | q.1 < q.2}.indicator (fun q => deriv ψ q.1 • b q.2)
  have hKm : AEStronglyMeasurable K (volume.prod volume) :=
    (((hdc.comp continuous_fst).stronglyMeasurable).smul
      (hb.comp_measurable measurable_snd)).indicator
      (measurableSet_lt measurable_fst measurable_snd) |>.aestronglyMeasurable
  have hdom : Integrable (fun q : ℝ × ℝ => |deriv ψ q.1| * (Ioi δ).indicator (fun s => ‖b s‖) q.2)
      (volume.prod volume) :=
    hdi.abs.mul_prod ((integrable_indicator_iff measurableSet_Ioi).2 hbi.norm)
  have hKi : Integrable K (volume.prod volume) := by
    refine hdom.mono' hKm (ae_of_all _ fun q => ?_)
    simp only [K, indicator, mem_ofPred_eq]
    split_ifs with h1 h2
    · rw [norm_smul, Real.norm_eq_abs]
    · by_cases hd : deriv ψ q.1 = 0
      · simp [hd]
      · exfalso
        have hq : q.1 ∈ tsupport ψ :=
          tsupport_deriv_subset (subset_tsupport _ hd)
        exact h2 (lt_of_le_of_lt (hK hq).1 h1)
    all_goals (simp only [norm_zero]; positivity)
  have hL : ∫ r, deriv ψ r • tailInt b r = ∫ r, ∫ s, K (r, s) := by
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    simp only [tailInt, K]
    rw [← integral_smul, ← integral_indicator measurableSet_Ioi]
    rfl
  have hprim (s : ℝ) : ∫ r in Iio s, deriv ψ r = ψ s := by
    rw [setIntegral_congr_set Iio_ae_eq_Iic]
    have hlim : Tendsto ψ atBot (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_lt_atBot δ] with x hx
      refine (image_eq_zero_of_notMem_tsupport fun h => ?_).symm
      linarith [(hK h).1]
    rw [integral_Iic_of_hasDerivAt_of_tendsto hψ.continuous.continuousWithinAt
      (fun x _ => ((hψ.differentiable (by simp)) x).hasDerivAt) hdi.integrableOn hlim, sub_zero]
  rw [hL, integral_integral_swap (f := fun r s => K (r, s)) hKi]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  have : (fun r => K (r, s)) = (Iio s).indicator (fun r => deriv ψ r • b s) := by
    funext r
    simp only [K, indicator, mem_ofPred_eq, mem_Iio]
  simp only
  rw [this, integral_indicator measurableSet_Iio, integral_smul_const, hprim]

/-! ## The radial Hardy inequality -/

/-- **One-dimensional Hardy inequality for weak derivatives.** If `a' = b` weakly on `(0, ∞)`,
`∫₀^∞ ‖a‖² < ⊤` and `∫₀^∞ r² ‖b‖² < ⊤`, then `∫₀^∞ ‖a‖² ≤ 4 ∫₀^∞ r² ‖b‖²`. -/
theorem radial_hardy [CompleteSpace H] {a b : ℝ → H} (ha : StronglyMeasurable a)
    (hb : StronglyMeasurable b) (ha2 : ∫⁻ r in Ioi 0, ‖a r‖ₑ ^ 2 < ⊤)
    (hb2 : ∫⁻ r in Ioi 0, ENNReal.ofReal (r ^ 2) * ‖b r‖ₑ ^ 2 < ⊤)
    (hweak : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioi 0 →
      ∫ r, deriv ψ r • a r = -∫ r, ψ r • b r) :
    ∫⁻ r in Ioi 0, ‖a r‖ₑ ^ 2 ≤ 4 * ∫⁻ r in Ioi 0, ENNReal.ofReal (r ^ 2) * ‖b r‖ₑ ^ 2 := by
  set μ := volume.restrict (Ioi (0 : ℝ))
  have haL : MemLp a 2 μ := (memLp_two_iff_lintegral ha.aestronglyMeasurable).2 ha2
  have hTm : AEStronglyMeasurable (tailInt b) μ := (stronglyMeasurable_tailInt hb).restrict
  have hTL : MemLp (tailInt b) 2 μ :=
    (memLp_two_iff_lintegral hTm).2 ((lintegral_tailInt_sq_le hb).trans_lt
      (ENNReal.mul_lt_top (by norm_num) hb2))
  have huL : MemLp (fun r => a r + tailInt b r) 2 μ := haL.add hTL
  have hu : LocallyIntegrable (fun r => a r + tailInt b r) μ := huL.locallyIntegrable (by norm_num)
  obtain ⟨c, hc⟩ := ae_eq_const_of_weakDeriv_zero hu fun ψ hψ hcs hsub => by
    have h1 := integrable_deriv_test_smul (haL.locallyIntegrable (by norm_num)) hψ hcs hsub
    have h2 := integrable_deriv_test_smul (hTL.locallyIntegrable (by norm_num)) hψ hcs hsub
    simp only [smul_add]
    rw [integral_add h1 h2, hweak ψ hψ hcs hsub, integral_deriv_smul_tailInt hb hb2 hψ hcs hsub,
      neg_add_cancel]
  have hc' : ∀ᵐ r ∂μ, a r + tailInt b r = c := (ae_restrict_iff' measurableSet_Ioi).2 hc
  have hc0 : c = 0 := by
    have hcL : MemLp (fun _ : ℝ => c) 2 μ := huL.ae_eq hc'
    rcases (memLp_const_iff (by norm_num) (by norm_num)).1 hcL with h | h
    · exact h
    · exfalso
      simp [μ, Measure.restrict_apply MeasurableSet.univ] at h
  have hae : ∀ᵐ r ∂μ, ‖a r‖ₑ ^ 2 = ‖tailInt b r‖ₑ ^ 2 := by
    filter_upwards [hc'] with r hr
    rw [hc0, add_eq_zero_iff_eq_neg] at hr
    rw [hr, eNorm_neg]
  rw [lintegral_congr_ae hae]
  exact lintegral_tailInt_sq_le hb

end ThermalCrystals.Ground
