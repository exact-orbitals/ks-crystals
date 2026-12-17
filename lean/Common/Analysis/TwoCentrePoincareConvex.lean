import Mathlib

/-! # Shared analysis lemmas: TwoCentrePoincareConvex

Declarations used by more than one library. Their names keep the namespace in which
they were first stated. -/

open MeasureTheory Set Filter Topology Module
open scoped ENNReal NNReal

namespace TwoCentre.PoincareConvex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E]

/-- Cauchy–Schwarz on a probability space: `(∫ a)² ≤ ∫ a²`. -/
lemma sq_integral_le_integral_sq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {a : α → ℝ} (ha : Integrable a ν)
    (ha2 : Integrable (fun t => a t ^ 2) ν) :
    (∫ t, a t ∂ν) ^ 2 ≤ ∫ t, a t ^ 2 ∂ν := by
  set m := ∫ t, a t ∂ν
  have h0 : 0 ≤ ∫ t, (a t - m) ^ 2 ∂ν := integral_nonneg fun t => sq_nonneg _
  have e : (fun t => (a t - m) ^ 2) = fun t => (a t ^ 2 - (2 * m) * a t) + m ^ 2 := by
    ext t; ring
  rw [e, integral_add (f := fun t => a t ^ 2 - (2 * m) * a t) (g := fun _ => m ^ 2)
    (ha2.sub (ha.const_mul _)) (integrable_const _),
    integral_sub (f := fun t => a t ^ 2) (g := fun t => (2 * m) * a t) ha2 (ha.const_mul _),
    integral_const_mul, integral_const] at h0
  simp only [probReal_univ, smul_eq_mul, one_mul] at h0
  nlinarith

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- `y + t (x − y) = t x + (1 − t) y`. -/
lemma segment_eq (x y : E) (t : ℝ) : y + t • (x - y) = t • x + (1 - t) • y := by
  simp only [smul_sub, sub_smul, one_smul]
  abel

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- `y + t (x − y) = (1 − t) y + t x`. -/
lemma segment_eq' (x y : E) (t : ℝ) : y + t • (x - y) = (1 - t) • y + t • x := by
  rw [segment_eq, add_comm]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma segment_mem {Ω : Set E} (hΩc : Convex ℝ Ω) {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : y + t • (x - y) ∈ Ω := by
  rw [segment_eq']
  exact hΩc hy hx (by linarith) ht0 (by ring)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma continuous_segment : Continuous fun p : (E × E) × ℝ => p.1.2 + p.2 • (p.1.1 - p.1.2) := by
  fun_prop

/-- `|t⁻ⁿ| ≤ 2ⁿ` for `1/2 ≤ t ≤ 1`. -/
lemma ofReal_inv_pow_le {t : ℝ} (ht : 1 / 2 ≤ t) (n : ℕ) :
    ENNReal.ofReal |(t ^ n)⁻¹| ≤ 2 ^ n := by
  have ht0 : 0 < t := by linarith
  rw [abs_of_nonneg (by positivity), ← inv_pow]
  have h1 : t⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ ht0 (by norm_num)]
    linarith
  calc ENNReal.ofReal (t⁻¹ ^ n) ≤ ENNReal.ofReal (2 ^ n) :=
        ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) h1 n)
    _ = 2 ^ n := by rw [ENNReal.ofReal_pow (by norm_num)]; simp

section Haar

variable (μ : Measure E) [μ.IsAddHaarMeasure]

/-- `∫⁻ g(t x + a) dx = |t⁻ⁿ| ∫⁻ g` for an additive Haar measure and `t ≠ 0`. -/
lemma lintegral_comp_smul_add {g : E → ℝ≥0∞} (hg : Measurable g) {t : ℝ} (ht : t ≠ 0) (a : E) :
    ∫⁻ x, g (t • x + a) ∂μ = ENNReal.ofReal |(t ^ finrank ℝ E)⁻¹| * ∫⁻ x, g x ∂μ := by
  have hm : Measurable fun x : E => t • x := measurable_const_smul t
  have h1 : ∫⁻ x, g (t • x + a) ∂μ = ∫⁻ y, g (y + a) ∂(Measure.map (fun x => t • x) μ) :=
    (lintegral_map (hg.comp (measurable_id.add_const a)) hm).symm
  rw [h1, Measure.map_addHaar_smul μ ht, lintegral_smul_measure, lintegral_add_right_eq_self,
    smul_eq_mul]

/-- The averaged segment integral: `∫_{Ω×Ω} ∫₀¹ G(y + t(x − y)) dt ≤ 2ⁿ μ(Ω) ∫ G`. -/
lemma lintegral_segment_le (Ω : Set E) {G : E → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ q, (∫⁻ t in Ioc (0 : ℝ) 1, G (q.2 + t • (q.1 - q.2))) ∂((μ.restrict Ω).prod (μ.restrict Ω))
      ≤ 2 ^ finrank ℝ E * μ Ω * ∫⁻ z, G z ∂μ := by
  set n := finrank ℝ E
  have hF : Measurable fun p : (E × E) × ℝ => G (p.1.2 + p.2 • (p.1.1 - p.1.2)) :=
    hG.comp continuous_segment.measurable
  rw [lintegral_lintegral_swap hF.aemeasurable]
  have hbound : ∀ t ∈ Ioc (0 : ℝ) 1,
      ∫⁻ q, G (q.2 + t • (q.1 - q.2)) ∂((μ.restrict Ω).prod (μ.restrict Ω)) ≤
        2 ^ n * μ Ω * ∫⁻ z, G z ∂μ := by
    intro t ht
    have hFt : Measurable fun q : E × E => G (q.2 + t • (q.1 - q.2)) :=
      hF.comp (measurable_id.prodMk measurable_const)
    rcases le_or_gt (1 / 2) t with h | h
    · -- change variables in `x`
      rw [lintegral_prod_symm' _ hFt]
      have hin : ∀ y, ∫⁻ x, G (y + t • (x - y)) ∂(μ.restrict Ω) ≤ 2 ^ n * ∫⁻ z, G z ∂μ := by
        intro y
        calc ∫⁻ x, G (y + t • (x - y)) ∂(μ.restrict Ω) ≤ ∫⁻ x, G (y + t • (x - y)) ∂μ :=
              lintegral_mono' Measure.restrict_le_self le_rfl
          _ = ∫⁻ x, G (t • x + (1 - t) • y) ∂μ := by simp_rw [segment_eq]
          _ = ENNReal.ofReal |(t ^ n)⁻¹| * ∫⁻ z, G z ∂μ :=
              lintegral_comp_smul_add μ hG (by linarith) _
          _ ≤ 2 ^ n * ∫⁻ z, G z ∂μ := by gcongr; exact ofReal_inv_pow_le h n
      calc ∫⁻ y, ∫⁻ x, G (y + t • (x - y)) ∂(μ.restrict Ω) ∂(μ.restrict Ω)
          ≤ ∫⁻ _y, 2 ^ n * ∫⁻ z, G z ∂μ ∂(μ.restrict Ω) := lintegral_mono hin
        _ = 2 ^ n * μ Ω * ∫⁻ z, G z ∂μ := by
          rw [lintegral_const, Measure.restrict_apply_univ]; ring
    · -- change variables in `y`
      rw [lintegral_prod _ hFt.aemeasurable]
      have h1t : 1 / 2 ≤ 1 - t := by linarith
      have hin : ∀ x, ∫⁻ y, G (y + t • (x - y)) ∂(μ.restrict Ω) ≤ 2 ^ n * ∫⁻ z, G z ∂μ := by
        intro x
        calc ∫⁻ y, G (y + t • (x - y)) ∂(μ.restrict Ω) ≤ ∫⁻ y, G (y + t • (x - y)) ∂μ :=
              lintegral_mono' Measure.restrict_le_self le_rfl
          _ = ∫⁻ y, G ((1 - t) • y + t • x) ∂μ := by simp_rw [segment_eq']
          _ = ENNReal.ofReal |((1 - t) ^ n)⁻¹| * ∫⁻ z, G z ∂μ :=
              lintegral_comp_smul_add μ hG (by linarith) _
          _ ≤ 2 ^ n * ∫⁻ z, G z ∂μ := by gcongr; exact ofReal_inv_pow_le h1t n
      calc ∫⁻ x, ∫⁻ y, G (y + t • (x - y)) ∂(μ.restrict Ω) ∂(μ.restrict Ω)
          ≤ ∫⁻ _x, 2 ^ n * ∫⁻ z, G z ∂μ ∂(μ.restrict Ω) := lintegral_mono hin
        _ = 2 ^ n * μ Ω * ∫⁻ z, G z ∂μ := by
          rw [lintegral_const, Measure.restrict_apply_univ]; ring
  calc ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ q, G (q.2 + t • (q.1 - q.2)) ∂((μ.restrict Ω).prod (μ.restrict Ω))
      ≤ ∫⁻ _t in Ioc (0 : ℝ) 1, 2 ^ n * μ Ω * ∫⁻ z, G z ∂μ :=
        setLIntegral_mono' measurableSet_Ioc hbound
    _ = 2 ^ n * μ Ω * ∫⁻ z, G z ∂μ := by
        rw [setLIntegral_const, Real.volume_Ioc]; simp

/-- Rademacher's theorem along segments: for `μ ⊗ μ`-a.e. pair `(x, y) ∈ Ω × Ω`, `f` is
differentiable at `y + t(x − y)` for a.e. `t ∈ (0, 1]`. -/
lemma ae_segment_differentiableAt {Ω : Set E} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) {K : ℝ≥0}
    {f : E → ℝ} (hf : LipschitzOnWith K f Ω) :
    ∀ᵐ q ∂((μ.restrict Ω).prod (μ.restrict Ω)), ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)),
      DifferentiableAt ℝ f (q.2 + t • (q.1 - q.2)) := by
  set N : Set E := Ω ∩ {z | DifferentiableAt ℝ f z}ᶜ with hNdef
  have hNm : MeasurableSet N :=
    hΩo.measurableSet.inter (measurableSet_of_differentiableAt ℝ f).compl
  have hN0 : μ N = 0 := by
    have hae := hf.ae_differentiableWithinAt_of_mem (μ := μ)
    rw [ae_iff] at hae
    refine measure_mono_null (fun z hz => ?_) hae
    simp only [mem_ofPred_eq, not_imp]
    refine ⟨hz.1, fun h => hz.2 ?_⟩
    exact h.differentiableAt (hΩo.mem_nhds hz.1)
  set F : (E × E) × ℝ → ℝ≥0∞ := fun p => N.indicator 1 (p.1.2 + p.2 • (p.1.1 - p.1.2)) with hFdef
  have hF : Measurable F := (measurable_one.indicator hNm).comp continuous_segment.measurable
  have hzero : ∫⁻ q, (∫⁻ t in Ioc (0 : ℝ) 1, F (q, t)) ∂(μ.prod μ) = 0 := by
    rw [lintegral_lintegral_swap (hF.aemeasurable)]
    have : ∀ t ∈ Ioc (0 : ℝ) 1, ∫⁻ q, F (q, t) ∂(μ.prod μ) = 0 := by
      intro t ht
      have hFt : Measurable fun q : E × E => F (q, t) :=
        hF.comp (measurable_id.prodMk measurable_const)
      rw [lintegral_prod_symm' _ hFt]
      have hin : ∀ y, ∫⁻ x, F ((x, y), t) ∂μ = 0 := by
        intro y
        simp only [hFdef]
        simp_rw [segment_eq]
        rw [lintegral_comp_smul_add μ (measurable_one.indicator hNm) ht.1.ne' _,
          lintegral_indicator_one hNm, hN0, mul_zero]
      simp [hin]
    rw [setLIntegral_congr_fun measurableSet_Ioc this]
    simp
  have hm : Measurable fun q : E × E => ∫⁻ t in Ioc (0 : ℝ) 1, F (q, t) := hF.lintegral_prod_right'
  rw [lintegral_eq_zero_iff hm] at hzero
  have hzero' : ∀ᵐ q ∂(μ.prod μ), ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)), F (q, t) = 0 := by
    filter_upwards [hzero] with q hq
    have hq' : ∫⁻ t in Ioc (0 : ℝ) 1, F (q, t) = 0 := hq
    exact (lintegral_eq_zero_iff (hF.comp (measurable_const.prodMk measurable_id))).1 hq'
  have hle : (μ.restrict Ω).prod (μ.restrict Ω) ≤ μ.prod μ := by
    rw [Measure.prod_restrict]; exact Measure.restrict_le_self
  have hmem : ∀ᵐ q ∂((μ.restrict Ω).prod (μ.restrict Ω)), q ∈ Ω ×ˢ Ω := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (hΩo.measurableSet.prod hΩo.measurableSet)
  filter_upwards [ae_mono hle hzero', hmem] with q hq hqm
  filter_upwards [hq, ae_restrict_mem measurableSet_Ioc] with t ht htI
  have hpΩ : q.2 + t • (q.1 - q.2) ∈ Ω := segment_mem hΩc hqm.1 hqm.2 htI.1.le htI.2
  by_contra hnd
  have hpN : q.2 + t • (q.1 - q.2) ∈ N := ⟨hpΩ, hnd⟩
  simp only [hFdef, Set.indicator_of_mem hpN, Pi.one_apply] at ht
  exact one_ne_zero ht

end Haar

omit [FiniteDimensional ℝ E] in
/-- For `x, y ∈ Ω` such that `f` is differentiable at `y + t(x − y)` for a.e. `t ∈ (0, 1]`:
`(f x − f y)² ≤ ‖x − y‖² ∫₀¹ ‖Df(y + t(x − y))‖² dt`. -/
lemma sq_sub_le_segment {Ω : Set E} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) {K : ℝ≥0} {f : E → ℝ}
    (hf : LipschitzOnWith K f Ω) {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω)
    (hd : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)), DifferentiableAt ℝ f (y + t • (x - y))) :
    (f x - f y) ^ 2 ≤
      ‖x - y‖ ^ 2 * ∫ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (y + t • (x - y))‖ ^ 2 := by
  set p : ℝ → E := fun t => y + t • (x - y) with hpdef
  have hpL : LipschitzWith ‖x - y‖₊ p := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    simp only [hpdef, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
      Real.norm_eq_abs, coe_nnNorm]
    rw [mul_comm]
  have hmaps : MapsTo p (uIcc 0 1) Ω := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    exact segment_mem hΩc hx hy ht.1 ht.2
  have hac : AbsolutelyContinuousOnInterval (f ∘ p) 0 1 :=
    hf.comp_absolutelyContinuousOnInterval hmaps hpL.lipschitzOnWith.absolutelyContinuousOnInterval
  have hftc := hac.integral_deriv_eq_sub
  have hp0 : p 0 = y := by simp [hpdef]
  have hp1 : p 1 = x := by simp [hpdef]
  simp only [Function.comp_apply, hp0, hp1] at hftc
  rw [intervalIntegral.integral_of_le zero_le_one] at hftc
  set a : ℝ → ℝ := fun t => fderiv ℝ f (p t) (x - y) with hadef
  have hderiv : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)), deriv (f ∘ p) t = a t := by
    filter_upwards [hd] with t ht
    have hpd : HasDerivAt p (x - y) t := by
      have := ((hasDerivAt_id t).smul_const (x - y)).const_add y
      simpa [hpdef] using this
    exact (ht.hasFDerivAt.comp_hasDerivAt t hpd).deriv
  have hfxy : f x - f y = ∫ t in Ioc (0 : ℝ) 1, a t := by
    rw [← hftc]; exact integral_congr_ae hderiv
  set b : ℝ → ℝ := fun t => ‖fderiv ℝ f (p t)‖ with hbdef
  have hDm : Measurable fun t => fderiv ℝ f (p t) :=
    (measurable_fderiv ℝ f).comp hpL.continuous.measurable
  have hcont : Continuous fun L : E →L[ℝ] ℝ => L (x - y) := by fun_prop
  have ham : Measurable a := hcont.measurable.comp hDm
  have hbm : Measurable b := hDm.norm
  have hab : ∀ t, |a t| ≤ b t * ‖x - y‖ := fun t => by
    simpa [hadef, hbdef, Real.norm_eq_abs] using (fderiv ℝ f (p t)).le_opNorm (x - y)
  have hbK : ∀ t ∈ Ioc (0 : ℝ) 1, b t ≤ K := fun t ht =>
    norm_fderiv_le_of_lipschitzOn ℝ (hΩo.mem_nhds (hmaps (by
      rw [uIcc_of_le zero_le_one]; exact Ioc_subset_Icc_self ht))) hf
  have hb0 : ∀ t, 0 ≤ b t := fun t => norm_nonneg _
  have : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Ioc]⟩
  have hbound : ∀ {g : ℝ → ℝ} (C : ℝ), (∀ t ∈ Ioc (0 : ℝ) 1, ‖g t‖ ≤ C) →
      ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)), ‖g t‖ ≤ C := fun C h =>
    (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ h)
  have hai : Integrable a (volume.restrict (Ioc (0 : ℝ) 1)) :=
    Integrable.of_bound ham.aestronglyMeasurable (K * ‖x - y‖) (hbound _ fun t ht => by
      rw [Real.norm_eq_abs]
      exact (hab t).trans (mul_le_mul_of_nonneg_right (hbK t ht) (norm_nonneg _)))
  have ha2i : Integrable (fun t => a t ^ 2) (volume.restrict (Ioc (0 : ℝ) 1)) :=
    Integrable.of_bound (ham.pow_const 2).aestronglyMeasurable ((K * ‖x - y‖) ^ 2)
      (hbound _ fun t ht => by
        rw [Real.norm_eq_abs, abs_pow, sq_abs]
        have h1 := (hab t).trans (mul_le_mul_of_nonneg_right (hbK t ht) (norm_nonneg _))
        have h2 := abs_nonneg (a t)
        rw [← sq_abs]
        exact pow_le_pow_left₀ h2 h1 2)
  have hb2i : Integrable (fun t => b t ^ 2) (volume.restrict (Ioc (0 : ℝ) 1)) :=
    Integrable.of_bound (hbm.pow_const 2).aestronglyMeasurable ((K : ℝ) ^ 2)
      (hbound _ fun t ht => by
        rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg (hb0 t)]
        exact pow_le_pow_left₀ (hb0 t) (hbK t ht) 2)
  rw [hfxy]
  calc (∫ t in Ioc (0 : ℝ) 1, a t) ^ 2 ≤ ∫ t in Ioc (0 : ℝ) 1, a t ^ 2 :=
        sq_integral_le_integral_sq hai ha2i
    _ ≤ ∫ t in Ioc (0 : ℝ) 1, ‖x - y‖ ^ 2 * b t ^ 2 :=
        integral_mono ha2i (hb2i.const_mul _) fun t => by
          have h := hab t
          rw [← sq_abs (a t), show ‖x - y‖ ^ 2 * b t ^ 2 = (b t * ‖x - y‖) ^ 2 by ring]
          exact pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = ‖x - y‖ ^ 2 * ∫ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (y + t • (x - y))‖ ^ 2 :=
        integral_const_mul _ _

/-- `∫ (A f² + B f + C) = A ∫ f² + B ∫ f + C ν(α)` on a finite measure space. -/
lemma integral_quad {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {f : α → ℝ} (hf : Integrable f ν) (hf2 : Integrable (fun x => f x ^ 2) ν) (A B C : ℝ) :
    ∫ x, (A * f x ^ 2 + B * f x + C) ∂ν =
      A * ∫ x, f x ^ 2 ∂ν + B * ∫ x, f x ∂ν + ν.real univ * C := by
  rw [integral_add (f := fun x => A * f x ^ 2 + B * f x) (g := fun _ => C)
      ((hf2.const_mul A).add (hf.const_mul B)) (integrable_const _),
    integral_add (f := fun x => A * f x ^ 2) (g := fun x => B * f x)
      (hf2.const_mul A) (hf.const_mul B),
    integral_const_mul, integral_const_mul, integral_const, smul_eq_mul]

/-- `∫∫ (f x − f y)² = 2 ν(α) ∫ (f − f̄)²` with `f̄ = ν(α)⁻¹ ∫ f`. -/
lemma integral_prod_sq_sub {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {f : α → ℝ} (hf : Integrable f ν) (hf2 : Integrable (fun x => f x ^ 2) ν)
    (hint : Integrable (fun q : α × α => (f q.1 - f q.2) ^ 2) (ν.prod ν))
    (hV : 0 < ν.real univ) :
    ∫ q, (f q.1 - f q.2) ^ 2 ∂(ν.prod ν) =
      2 * ν.real univ * ∫ x, (f x - (ν.real univ)⁻¹ * ∫ y, f y ∂ν) ^ 2 ∂ν := by
  set V := ν.real univ
  set I1 := ∫ y, f y ∂ν
  set I2 := ∫ y, f y ^ 2 ∂ν
  rw [integral_prod _ hint]
  have hin : ∀ x, ∫ y, (f (x, y).1 - f (x, y).2) ^ 2 ∂ν = V * f x ^ 2 + (-2 * I1) * f x + I2 := by
    intro x
    have e : (fun y => (f (x, y).1 - f (x, y).2) ^ 2) =
        fun y => 1 * f y ^ 2 + (-2 * f x) * f y + f x ^ 2 := by
      ext y; simp only; ring
    rw [e, integral_quad hf hf2]
    ring
  simp_rw [hin]
  rw [integral_quad hf hf2]
  have e2 : (fun x => (f x - V⁻¹ * I1) ^ 2) = fun x => 1 * f x ^ 2 + (-2 * V⁻¹ * I1) * f x +
      (V⁻¹ * I1) ^ 2 := by
    ext x; ring
  rw [e2, integral_quad hf hf2]
  field_simp
  ring

section Main

variable (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Poincaré inequality on a bounded convex open set, globally Lipschitz `f`.** -/
theorem poincare_convex_of_lipschitzWith {Ω : Set E} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    {δ : ℝ} (hδ : ∀ x ∈ Ω, ∀ y ∈ Ω, dist x y ≤ δ) {K : ℝ≥0} {f : E → ℝ}
    (hf : LipschitzWith K f) :
    ∫ x in Ω, (f x - ⨍ y in Ω, f y ∂μ) ^ 2 ∂μ ≤
      2 ^ finrank ℝ E / 2 * δ ^ 2 * ∫ x in Ω, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
  rcases Ω.eq_empty_or_nonempty with hΩe | ⟨x₀, hx₀⟩
  · subst hΩe; simp
  set n := finrank ℝ E
  have hδ0 : 0 ≤ δ := by have := hδ x₀ hx₀ x₀ hx₀; rwa [dist_self] at this
  have hΩm : MeasurableSet Ω := hΩo.measurableSet
  have hsub : Ω ⊆ Metric.closedBall x₀ δ := fun x hx => by
    rw [Metric.mem_closedBall]; exact hδ x hx x₀ hx₀
  have hfin : μ Ω < ∞ := (measure_mono hsub).trans_lt measure_closedBall_lt_top
  have hpos : 0 < μ Ω := hΩo.measure_pos μ ⟨x₀, hx₀⟩
  set ν := μ.restrict Ω with hνdef
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 hfin.ne
  set V := μ.real Ω with hVdef
  have hV : 0 < V := ENNReal.toReal_pos hpos.ne' hfin.ne
  have hνV : ν.real univ = V := measureReal_restrict_apply_univ Ω
  -- `f` is bounded on `Ω`
  set M := |f x₀| + K * δ
  have hfb : ∀ x ∈ Ω, |f x| ≤ M := by
    intro x hx
    have h1 : |f x - f x₀| ≤ K * δ := by
      rw [← Real.dist_eq]
      exact (hf.dist_le_mul x x₀).trans (mul_le_mul_of_nonneg_left (hδ x hx x₀ hx₀) K.2)
    have := abs_sub_abs_le_abs_sub (f x) (f x₀)
    linarith
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hfb x₀ hx₀)
  have hfc : Continuous f := hf.continuous
  have honΩ : ∀ {g : E → ℝ} (C : ℝ), (∀ x ∈ Ω, ‖g x‖ ≤ C) → ∀ᵐ x ∂ν, ‖g x‖ ≤ C :=
    fun C h => (ae_restrict_iff' hΩm).2 (ae_of_all _ h)
  have hfi : Integrable f ν := Integrable.of_bound hfc.aestronglyMeasurable M
    (honΩ _ fun x hx => by rw [Real.norm_eq_abs]; exact hfb x hx)
  have hf2i : Integrable (fun x => f x ^ 2) ν :=
    Integrable.of_bound (hfc.pow 2).aestronglyMeasurable (M ^ 2) (honΩ _ fun x hx => by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hfb x hx) 2)
  have hmem : ∀ᵐ q ∂(ν.prod ν), q ∈ Ω ×ˢ Ω := by
    rw [hνdef, Measure.prod_restrict]; exact ae_restrict_mem (hΩm.prod hΩm)
  have hint : Integrable (fun q : E × E => (f q.1 - f q.2) ^ 2) (ν.prod ν) := by
    refine Integrable.of_bound (((hfc.comp continuous_fst).sub
      (hfc.comp continuous_snd)).pow 2).aestronglyMeasurable ((2 * M) ^ 2) ?_
    filter_upwards [hmem] with q hq
    rw [Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    have := abs_sub (f q.1) (f q.2)
    linarith [hfb _ hq.1, hfb _ hq.2]
  -- the gradient term
  have hDm : Measurable fun x => ‖fderiv ℝ f x‖ ^ 2 := (measurable_fderiv ℝ f).norm.pow_const 2
  have hDb : ∀ x, ‖‖fderiv ℝ f x‖ ^ 2‖ ≤ (K : ℝ) ^ 2 := fun x => by
    rw [Real.norm_eq_abs, abs_pow, abs_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hf) 2
  have hDi : Integrable (fun x => ‖fderiv ℝ f x‖ ^ 2) ν :=
    Integrable.of_bound hDm.aestronglyMeasurable _ (ae_of_all _ hDb)
  set G : E → ℝ≥0∞ := Ω.indicator fun z => ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2) with hGdef
  have hGm : Measurable G := (ENNReal.measurable_ofReal.comp hDm).indicator hΩm
  have hGint : ∫⁻ z, G z ∂μ = ENNReal.ofReal (∫ x in Ω, ‖fderiv ℝ f x‖ ^ 2 ∂μ) := by
    rw [hGdef, lintegral_indicator hΩm,
      ofReal_integral_eq_lintegral_ofReal hDi (ae_of_all _ fun _ => by positivity)]
  -- the segment bound, pairwise
  have hseg : ∀ᵐ q ∂(ν.prod ν), ENNReal.ofReal ((f q.1 - f q.2) ^ 2) ≤
      ENNReal.ofReal (δ ^ 2) * ∫⁻ t in Ioc (0 : ℝ) 1, G (q.2 + t • (q.1 - q.2)) := by
    filter_upwards [ae_segment_differentiableAt μ hΩo hΩc hf.lipschitzOnWith, hmem]
      with q hq hqm
    have h1 := sq_sub_le_segment hΩo hΩc hf.lipschitzOnWith hqm.1 hqm.2 hq
    have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
      isFiniteMeasure_restrict.2 (by simp [Real.volume_Ioc])
    have hsm : Measurable fun t : ℝ => q.2 + t • (q.1 - q.2) := by fun_prop
    have hIi : Integrable (fun t => ‖fderiv ℝ f (q.2 + t • (q.1 - q.2))‖ ^ 2)
        (volume.restrict (Ioc (0 : ℝ) 1)) :=
      Integrable.of_bound (hDm.comp hsm).aestronglyMeasurable _ (ae_of_all _ fun t => hDb _)
    have hI : ∫⁻ t in Ioc (0 : ℝ) 1, G (q.2 + t • (q.1 - q.2)) =
        ENNReal.ofReal (∫ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (q.2 + t • (q.1 - q.2))‖ ^ 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal hIi (ae_of_all _ fun _ => by positivity)]
      refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      rw [hGdef, indicator_of_mem (segment_mem hΩc hqm.1 hqm.2 ht.1.le ht.2)]
    rw [hI, ← ENNReal.ofReal_mul (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => by positivity))
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [← dist_eq_norm]; exact hδ _ hqm.1 _ hqm.2
  have hFm : Measurable fun q : E × E => ∫⁻ t in Ioc (0 : ℝ) 1, G (q.2 + t • (q.1 - q.2)) :=
    (hGm.comp continuous_segment.measurable).lintegral_prod_right'
  have hmain : ∫⁻ q, ENNReal.ofReal ((f q.1 - f q.2) ^ 2) ∂(ν.prod ν) ≤
      ENNReal.ofReal (δ ^ 2) * (2 ^ n * μ Ω * ∫⁻ z, G z ∂μ) := by
    calc ∫⁻ q, ENNReal.ofReal ((f q.1 - f q.2) ^ 2) ∂(ν.prod ν)
        ≤ ∫⁻ q, ENNReal.ofReal (δ ^ 2) * (∫⁻ t in Ioc (0 : ℝ) 1, G (q.2 + t • (q.1 - q.2)))
            ∂(ν.prod ν) := lintegral_mono_ae hseg
      _ = ENNReal.ofReal (δ ^ 2) * ∫⁻ q, (∫⁻ t in Ioc (0 : ℝ) 1, G (q.2 + t • (q.1 - q.2)))
            ∂(ν.prod ν) := lintegral_const_mul _ hFm
      _ ≤ _ := by gcongr; exact lintegral_segment_le μ Ω hGm
  have hid := integral_prod_sq_sub hfi hf2i hint (hνV ▸ hV)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => sq_nonneg _), hid,
    hGint, ← ofReal_measureReal hfin.ne] at hmain
  set X := ∫ x, (f x - (ν.real univ)⁻¹ * ∫ y, f y ∂ν) ^ 2 ∂ν with hXdef
  set Y := ∫ x in Ω, ‖fderiv ℝ f x‖ ^ 2 ∂μ with hYdef
  have hY0 : 0 ≤ Y := integral_nonneg fun _ => by positivity
  have e : ENNReal.ofReal (δ ^ 2) * (2 ^ n * ENNReal.ofReal V * ENNReal.ofReal Y) =
      ENNReal.ofReal (δ ^ 2 * (2 ^ n * V * Y)) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (p := 2) (by norm_num)]
    simp
  rw [hνV, e, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hmain
  have hgoal : ∫ x in Ω, (f x - ⨍ y in Ω, f y ∂μ) ^ 2 ∂μ = X := by
    rw [hXdef, setAverage_eq, hνV, smul_eq_mul]
  rw [hgoal]
  have key : (2 * V) * X ≤ (2 * V) * (2 ^ n / 2 * δ ^ 2 * Y) := by
    have : (2 * V) * (2 ^ n / 2 * δ ^ 2 * Y) = δ ^ 2 * (2 ^ n * V * Y) := by ring
    rw [hνV] at hXdef
    linarith
  exact le_of_mul_le_mul_left key (by positivity)

/-- **Poincaré inequality on a bounded convex open set** (`Ω` open and convex, `dist x y ≤ δ` on
`Ω`, `f` Lipschitz on `Ω`, gradient the Fréchet derivative):
`∫_Ω (f − f_Ω)² ≤ (2ⁿ/2) δ² ∫_Ω ‖Df‖²` with `f_Ω` the `μ`-mean of `f` over `Ω`. -/
theorem poincare_convex {Ω : Set E} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    {δ : ℝ} (hδ : ∀ x ∈ Ω, ∀ y ∈ Ω, dist x y ≤ δ) {K : ℝ≥0} {f : E → ℝ}
    (hf : LipschitzOnWith K f Ω) :
    ∫ x in Ω, (f x - ⨍ y in Ω, f y ∂μ) ^ 2 ∂μ ≤
      2 ^ finrank ℝ E / 2 * δ ^ 2 * ∫ x in Ω, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
  obtain ⟨g, hg, hfg⟩ := hf.extend_real
  have hΩm : MeasurableSet Ω := hΩo.measurableSet
  have hmean : ⨍ y in Ω, f y ∂μ = ⨍ y in Ω, g y ∂μ := by
    rw [setAverage_eq, setAverage_eq, setIntegral_congr_fun hΩm hfg]
  have h1 : ∫ x in Ω, (f x - ⨍ y in Ω, f y ∂μ) ^ 2 ∂μ =
      ∫ x in Ω, (g x - ⨍ y in Ω, g y ∂μ) ^ 2 ∂μ := by
    rw [hmean]
    exact setIntegral_congr_fun hΩm fun x hx => by simp only [hfg hx]
  have h2 : ∫ x in Ω, ‖fderiv ℝ f x‖ ^ 2 ∂μ = ∫ x in Ω, ‖fderiv ℝ g x‖ ^ 2 ∂μ := by
    refine setIntegral_congr_fun hΩm fun x hx => ?_
    have : f =ᶠ[𝓝 x] g := Filter.eventuallyEq_of_mem (hΩo.mem_nhds hx) hfg
    simp only [this.fderiv_eq]
  rw [h1, h2]
  exact poincare_convex_of_lipschitzWith μ hΩo hΩc hδ hg

/-- **Poincaré inequality on a ball** of radius `ρ`: `∫_B (f − f_B)² ≤ 2ⁿ⁺¹ ρ² ∫_B ‖Df‖²`. -/
theorem poincare_ball (c : E) (ρ : ℝ) {K : ℝ≥0} {f : E → ℝ}
    (hf : LipschitzOnWith K f (Metric.ball c ρ)) :
    ∫ x in Metric.ball c ρ, (f x - ⨍ y in Metric.ball c ρ, f y ∂μ) ^ 2 ∂μ ≤
      2 ^ (finrank ℝ E + 1) * ρ ^ 2 * ∫ x in Metric.ball c ρ, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
  have hδ : ∀ x ∈ Metric.ball c ρ, ∀ y ∈ Metric.ball c ρ, dist x y ≤ 2 * ρ := by
    intro x hx y hy
    rw [Metric.mem_ball] at hx hy
    have := dist_triangle_right x y c
    linarith
  have h := poincare_convex μ Metric.isOpen_ball (convex_ball c ρ) hδ hf
  have e : (2 : ℝ) ^ finrank ℝ E / 2 * (2 * ρ) ^ 2 = 2 ^ (finrank ℝ E + 1) * ρ ^ 2 := by
    rw [pow_succ]; ring
  rwa [e] at h

end Main

end TwoCentre.PoincareConvex
