import ThermalCrystals.Ground.HarmonicTangent.LocalConvergence

noncomputable section
namespace ThermalCrystals.Ground.HarmonicTangent

open MeasureTheory Filter Topology Set
open scoped Laplacian ContDiff Convolution InnerProductSpace ENNReal Topology

set_option maxHeartbeats 800000

def tent (R : ℝ) (x : Space) : ℝ := max 0 (min 1 (R + 1 - ‖x‖))

lemma tent_nonneg (R : ℝ) (x : Space) : 0 ≤ tent R x := le_max_left _ _
lemma tent_le_one (R : ℝ) (x : Space) : tent R x ≤ 1 := by
  unfold tent
  exact max_le zero_le_one (min_le_left _ _)

lemma tent_one_of_norm_le {R : ℝ} {x : Space} (hx : ‖x‖ ≤ R) : tent R x = 1 := by
  unfold tent
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

lemma tent_zero_of_norm_ge {R : ℝ} {x : Space} (hx : R + 1 ≤ ‖x‖) : tent R x = 0 := by
  unfold tent
  rw [min_eq_right (by linarith), max_eq_left (show R + 1 - ‖x‖ ≤ 0 by linarith)]

lemma tent_continuous (R : ℝ) : Continuous (tent R) := by
  unfold tent
  fun_prop

lemma tent_compact {R : ℝ} (hR : 0 ≤ R) : HasCompactSupport (tent R) := by
  apply (isCompact_closedBall (0 : Space) (R + 1)).of_isClosed_subset isClosed_closure
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  by_contra hn
  have hx' : R + 1 < ‖x‖ := by simpa using hn
  exact hx (tent_zero_of_norm_ge hx'.le)

lemma tent_mono {R S : ℝ} (hRS : R ≤ S) : tent R ≤ tent S := by
  intro x
  unfold tent
  gcongr

lemma tendsto_tent (x : Space) : Tendsto (fun n : ℕ => tent n x) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
  filter_upwards [eventually_ge_atTop N] with n hn
  have hnx : ‖x‖ ≤ (n : ℝ) := hN.trans (by exact_mod_cast hn)
  rw [tent_one_of_norm_le hnx]

lemma gaussian_continuous (b : ℝ) : Continuous (fun x : Space => Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2))) := by
  fun_prop

lemma tangentKernel_diagonal_continuous {Λ : (Space → ℂ) → (Space → ℂ) → ℂ}
    (hΛ : IsTangentForm Λ) (θ : Mollifier) : Continuous (fun ξ => (tangentKernel θ Λ ξ ξ).re) := by
  exact Complex.continuous_re.comp
    ((tangentKernel_continuous hΛ θ).comp (continuous_id.prodMk continuous_id))

lemma eventually_integrable_gaussian {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {F : ℕ → Space → H} {ℓ : ℝ}
    (hF : TangentData F ℓ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ i in atTop, Integrable (fun x => Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) * ‖F i x‖ ^ 2) := by
  have hg := hF.gauss b hb
  have hpos : 0 < b ^ (3 + 2 * ℓ) := Real.rpow_pos_of_pos hb _
  filter_upwards [hg.eventually (eventually_gt_nhds hpos)] with i hi
  by_contra hni
  rw [integral_undef hni] at hi
  exact (lt_irrefl 0 hi)

lemma gaussian_tail_eventually {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {F : ℕ → Space → H} {ℓ : ℝ}
    (hF : TangentData F ℓ) {b : ℝ} (hb : 0 < b) {η : ℝ} (hη : 0 < η) :
    ∃ R ≥ 1, ∀ᶠ i in atTop,
      (∫ x in (Metric.closedBall 0 R)ᶜ,
        Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) * ‖F i x‖ ^ 2) < η := by
  let L := (2 * b) ^ (3 + 2 * ℓ)
  have hL : 0 < L := Real.rpow_pos_of_pos (by positivity) _
  let a := 1 / (2 * b ^ 2) - 1 / (2 * (2 * b) ^ 2)
  have ha : 0 < a := by
    dsimp [a]
    have hb2 : 0 < b ^ 2 := sq_pos_of_pos hb
    have hden : 2 * (2 * b) ^ 2 = 4 * (2 * b ^ 2) := by ring
    rw [hden]
    have hinv : 1 / (4 * (2 * b ^ 2)) < 1 / (2 * b ^ 2) := by
      apply one_div_lt_one_div_of_lt (by positivity)
      linarith
    linarith
  have hsq : Tendsto (fun R : ℝ => R ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
  have hscaled : Tendsto (fun R : ℝ => a * R ^ 2) atTop atTop := hsq.const_mul_atTop ha
  have hneg : Tendsto (fun R : ℝ => -(a * R ^ 2)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hscaled
  have hc : Tendsto (fun R : ℝ => Real.exp (-a * R ^ 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_atBot.comp hneg
  obtain ⟨R₀, hR₀⟩ := (Metric.tendsto_atTop.mp hc) (η / (L + 1)) (by positivity)
  let R := max 1 R₀
  have hR : 1 ≤ R := le_max_left _ _
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hsmall : Real.exp (-a * R ^ 2) < η / (L + 1) := by
    have := hR₀ R (le_max_right _ _)
    simpa [Real.dist_eq, abs_of_pos (Real.exp_pos _)] using this
  refine ⟨R, hR, ?_⟩
  have hIb := eventually_integrable_gaussian hF hb
  have hI2b := eventually_integrable_gaussian hF (by positivity : 0 < 2 * b)
  have hA2 := (tendsto_order.mp (hF.gauss (2 * b) (by positivity))).2 (L + 1) (by linarith)
  filter_upwards [hIb, hI2b, hA2] with i hi hi2 hiA
  let g (c : ℝ) (x : Space) := Real.exp (-‖x‖ ^ 2 / (2 * c ^ 2)) * ‖F i x‖ ^ 2
  have hpoint (x : Space) (hx : x ∈ (Metric.closedBall 0 R)ᶜ) :
      g b x ≤ Real.exp (-a * R ^ 2) * g (2 * b) x := by
    have hxR : R ≤ ‖x‖ := by
      by_contra hn
      exact hx (by simpa [Metric.mem_closedBall, dist_zero_right] using (le_of_not_ge hn))
    have hsquare : R ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    have hexp : Real.exp (-a * ‖x‖ ^ 2) ≤ Real.exp (-a * R ^ 2) := by
      rw [Real.exp_le_exp]
      nlinarith
    have heq : -‖x‖ ^ 2 / (2 * b ^ 2) =
        -a * ‖x‖ ^ 2 + -‖x‖ ^ 2 / (2 * (2 * b) ^ 2) := by
      dsimp [a]
      ring
    dsimp [g]
    rw [heq, Real.exp_add]
    calc
      Real.exp (-a * ‖x‖ ^ 2) * Real.exp (-‖x‖ ^ 2 / (2 * (2 * b) ^ 2)) * ‖F i x‖ ^ 2 =
          Real.exp (-a * ‖x‖ ^ 2) *
            (Real.exp (-‖x‖ ^ 2 / (2 * (2 * b) ^ 2)) * ‖F i x‖ ^ 2) := by ring
      _ ≤ Real.exp (-a * R ^ 2) *
            (Real.exp (-‖x‖ ^ 2 / (2 * (2 * b) ^ 2)) * ‖F i x‖ ^ 2) := by
        gcongr
  have hmono := setIntegral_mono_on hi.integrableOn
    (hi2.const_mul (Real.exp (-a * R ^ 2))).integrableOn measurableSet_closedBall.compl hpoint
  calc
    _ ≤ ∫ x in (Metric.closedBall 0 R)ᶜ, Real.exp (-a * R ^ 2) * g (2 * b) x := hmono
    _ = Real.exp (-a * R ^ 2) * ∫ x in (Metric.closedBall 0 R)ᶜ, g (2 * b) x :=
      integral_const_mul _ _
    _ ≤ Real.exp (-a * R ^ 2) * ∫ x, g (2 * b) x :=
      mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hi2 (ae_of_all _ (fun x => by dsimp [g]; positivity)))
        (Real.exp_pos _).le
    _ < Real.exp (-a * R ^ 2) * (L + 1) :=
      mul_lt_mul_of_pos_left hiA (Real.exp_pos _)
    _ < η := by
      calc
        _ < η / (L + 1) * (L + 1) := mul_lt_mul_of_pos_right hsmall (by positivity)
        _ = η := div_mul_cancel₀ _ (by positivity)

lemma gaussian_diagonal_cutoffs {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {F : ℕ → Space → H} {ℓ : ℝ}
    (hF : TangentData F ℓ) {σ : ℕ → ℕ} (hσ : StrictMono σ)
    {Λ : (Space → ℂ) → (Space → ℂ) → ℂ} (hΛ : IsTangentForm Λ)
    (lim : ∀ φ h, IsTest φ → IsTest h → Tendsto (fun k => pairForm (F (σ k)) φ h) atTop (𝓝 (Λ φ h)))
    (harm : ∀ φ h, IsTest φ → IsTest h → Λ (Δ φ) h = 0 ∧ Λ φ (Δ h) = 0)
    (θ : Mollifier) {b : ℝ} (hb : 0 < b) :
    let G := fun x => Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) * (tangentKernel θ Λ x x).re
    let f := fun n : ℕ => fun x => tent n x * G x
    Integrable G ∧ Tendsto (fun n => ∫ x, f n x) atTop (𝓝 (∫ x, G x)) := by
  let G := fun x => Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) * (tangentKernel θ Λ x x).re
  let f := fun n : ℕ => fun x => tent n x * G x
  have hd0 (x : Space) : 0 ≤ (tangentKernel θ Λ x x).re :=
    (hΛ.pos (θ.test x) (θ.test_isTest x)).2
  have hG0 (x : Space) : 0 ≤ G x := mul_nonneg (Real.exp_pos _).le (hd0 x)
  have hf0 (n : ℕ) (x : Space) : 0 ≤ f n x := mul_nonneg (tent_nonneg _ _) (hG0 x)
  have hcontG : Continuous G := (gaussian_continuous b).mul (tangentKernel_diagonal_continuous hΛ θ)
  have hfint (n : ℕ) : Integrable (f n) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (tent_continuous _).mul hcontG
    · exact (tent_compact (Nat.cast_nonneg n)).mul_right
  have hmono : ∀ᵐ x, Monotone fun n => f n x := by
    apply ae_of_all
    intro x n m hnm
    exact mul_le_mul_of_nonneg_right (tent_mono (by exact_mod_cast hnm) x) (hG0 x)
  have htend : ∀ᵐ x, Tendsto (fun n => f n x) atTop (𝓝 (G x)) := by
    apply ae_of_all
    intro x
    simpa only [f, one_mul] using (tendsto_tent x).mul_const (G x)
  have hGfull := (hF.gauss b hb).comp hσ.tendsto_atTop
  let L := b ^ (3 + 2 * ℓ)
  have hL : 0 < L := Real.rpow_pos_of_pos hb _
  have hupper : ∀ᶠ k in atTop,
      (∫ x, Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) * ‖F (σ k) x‖ ^ 2) < L + 1 :=
    (tendsto_order.mp hGfull).2 (L + 1) (by linarith)
  have hint := hσ.tendsto_atTop.eventually (eventually_integrable_gaussian hF hb)
  have hf_bound (n : ℕ) : (∫ x, f n x) ≤ L + 1 := by
    have hconv := tendsto_weighted_norm_sq hF hΛ lim harm θ
      ((tent_continuous n).mul (gaussian_continuous b))
      ((tent_compact (Nat.cast_nonneg n)).mul_right)
    have hconv' : Tendsto (fun k => ∫ x, tent n x *
        (Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) * ‖F (σ k) x‖ ^ 2)) atTop
        (𝓝 (∫ x, f n x)) := by
      simpa only [f, G, Pi.mul_apply, mul_assoc] using hconv
    apply le_of_tendsto hconv'
    filter_upwards [hupper, hint] with k hk hik
    have hmeas : AEStronglyMeasurable
        (fun x => tent n x * (Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) * ‖F (σ k) x‖ ^ 2)) := by
      exact (tent_continuous n).aestronglyMeasurable.mul
        ((gaussian_continuous b).aestronglyMeasurable.mul ((hF.meas _).norm.pow 2))
    have hlocal : Integrable
        (fun x => tent n x * (Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) * ‖F (σ k) x‖ ^ 2)) := by
      apply hik.mono' hmeas
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (tent_nonneg _ _)
        (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)))]
      have ht := mul_le_mul_of_nonneg_right (tent_le_one n x)
        (show 0 ≤ Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) * ‖F (σ k) x‖ ^ 2 by positivity)
      simpa only [one_mul] using ht
    calc
      (∫ x, tent n x * (Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) * ‖F (σ k) x‖ ^ 2)) ≤
          ∫ x, Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) * ‖F (σ k) x‖ ^ 2 := by
        apply integral_mono_ae hlocal hik
        filter_upwards with x
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (tent_le_one n x)
          (show 0 ≤ Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) * ‖F (σ k) x‖ ^ 2 by positivity)
      _ ≤ L + 1 := hk.le
  have hlin : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (f n x)) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (G x))) := by
    apply lintegral_tendsto_of_tendsto_of_monotone
    · exact fun n => (hfint n).aemeasurable.ennreal_ofReal
    · filter_upwards [hmono] with x hx n m hnm
      exact ENNReal.ofReal_le_ofReal (hx hnm)
    · filter_upwards [htend] with x hx
      exact (ENNReal.continuous_ofReal.tendsto _).comp hx
  have hlin_bound : (∫⁻ x, ENNReal.ofReal (G x)) ≤ ENNReal.ofReal (L + 1) := by
    apply le_of_tendsto hlin
    apply Filter.Eventually.of_forall
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (hfint n) (ae_of_all _ (hf0 n))]
    exact ENNReal.ofReal_le_ofReal (hf_bound n)
  have hGint : Integrable G := by
    have hne : (∫⁻ x, ENNReal.ofReal (G x)) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlin_bound
    have hi := integrable_toReal_of_lintegral_ne_top hcontG.aemeasurable.ennreal_ofReal hne
    apply hi.congr
    filter_upwards with x
    exact ENNReal.toReal_ofReal (hG0 x)
  change Integrable G ∧ Tendsto (fun n => ∫ x, f n x) atTop (𝓝 (∫ x, G x))
  exact ⟨hGint, integral_tendsto_of_tendsto_of_monotone hfint hGint hmono htend⟩

lemma diagonal_gaussian_tail_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {F : ℕ → Space → H} {ℓ : ℝ}
    (hF : TangentData F ℓ) {σ : ℕ → ℕ} (hσ : StrictMono σ)
    {Λ : (Space → ℂ) → (Space → ℂ) → ℂ} (hΛ : IsTangentForm Λ)
    (lim : ∀ φ h, IsTest φ → IsTest h → Tendsto (fun k => pairForm (F (σ k)) φ h) atTop (𝓝 (Λ φ h)))
    (harm : ∀ φ h, IsTest φ → IsTest h → Λ (Δ φ) h = 0 ∧ Λ φ (Δ h) = 0)
    (θ : Mollifier) {b R η : ℝ} (hb : 0 < b) (hR : 0 ≤ R) (hη : 0 < η)
    (htail : ∀ᶠ k in atTop,
      (∫ x in (Metric.closedBall 0 R)ᶜ,
        Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) * ‖F (σ k) x‖ ^ 2) ≤ η) :
    (∫ x, (1 - tent R x) *
      (Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) * (tangentKernel θ Λ x x).re)) ≤ η := by
  let G := fun x => Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) * (tangentKernel θ Λ x x).re
  let H := fun x => (1 - tent R x) * G x
  let f := fun n : ℕ => fun x => tent n x * H x
  have hd0 (x : Space) : 0 ≤ (tangentKernel θ Λ x x).re :=
    (hΛ.pos (θ.test x) (θ.test_isTest x)).2
  have hG0 (x : Space) : 0 ≤ G x := mul_nonneg (Real.exp_pos _).le (hd0 x)
  have hH0 (x : Space) : 0 ≤ H x :=
    mul_nonneg (by linarith [tent_le_one R x]) (hG0 x)
  have hcontG : Continuous G := (gaussian_continuous b).mul (tangentKernel_diagonal_continuous hΛ θ)
  have hcontH : Continuous H := (continuous_const.sub (tent_continuous R)).mul hcontG
  obtain ⟨hGint, -⟩ := gaussian_diagonal_cutoffs hF hσ hΛ lim harm θ hb
  have hHint : Integrable H := by
    apply hGint.bdd_mul (continuous_const.sub (tent_continuous R)).aestronglyMeasurable
    apply ae_of_all
    intro x
    rw [Real.norm_eq_abs]
    change |1 - tent R x| ≤ 1
    rw [abs_le]
    constructor <;> linarith [tent_nonneg R x, tent_le_one R x]
  have hfint (n : ℕ) : Integrable (f n) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (tent_continuous _).mul hcontH
    · exact (tent_compact (Nat.cast_nonneg n)).mul_right
  have hmono : ∀ᵐ x, Monotone fun n => f n x := by
    apply ae_of_all
    intro x n m hnm
    exact mul_le_mul_of_nonneg_right (tent_mono (by exact_mod_cast hnm) x) (hH0 x)
  have htend : ∀ᵐ x, Tendsto (fun n => f n x) atTop (𝓝 (H x)) := by
    apply ae_of_all
    intro x
    simpa only [f, one_mul] using (tendsto_tent x).mul_const (H x)
  have hupper (n : ℕ) : ∀ᶠ k in atTop,
      (∫ x, tent n x * ((1 - tent R x) *
        (Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) * ‖F (σ k) x‖ ^ 2))) ≤ η := by
    filter_upwards [htail, hσ.tendsto_atTop.eventually (eventually_integrable_gaussian hF hb)]
      with k hk hik
    have hmeas : AEStronglyMeasurable (fun x => tent n x * ((1 - tent R x) *
        (Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) * ‖F (σ k) x‖ ^ 2))) := by
      exact (tent_continuous n).aestronglyMeasurable.mul
        (((continuous_const.sub (tent_continuous R)).aestronglyMeasurable).mul
          ((gaussian_continuous b).aestronglyMeasurable.mul ((hF.meas _).norm.pow 2)))
    have hpoint (x : Space) : tent n x * ((1 - tent R x) *
        (Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) * ‖F (σ k) x‖ ^ 2)) ≤
        Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) * ‖F (σ k) x‖ ^ 2 := by
      have hq : 0 ≤ Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) * ‖F (σ k) x‖ ^ 2 := by positivity
      calc
        _ ≤ 1 * ((1 - tent R x) *
            (Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) * ‖F (σ k) x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_right (tent_le_one n x)
            (mul_nonneg (by linarith [tent_le_one R x]) hq)
        _ ≤ 1 * (Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) * ‖F (σ k) x‖ ^ 2) := by
          have hfac : 1 - tent R x ≤ 1 := sub_le_self _ (tent_nonneg R x)
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hfac hq
        _ = _ := one_mul _
    have hlocal := hik.mono' hmeas (ae_of_all _ (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (tent_nonneg _ _)
        (mul_nonneg (by linarith [tent_le_one R x])
          (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))))]
      exact hpoint x))
    calc
      _ = ∫ x in (Metric.closedBall 0 R)ᶜ, tent n x * ((1 - tent R x) *
          (Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) * ‖F (σ k) x‖ ^ 2)) := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        have hx' : ‖x‖ ≤ R := by simpa using hx
        rw [tent_one_of_norm_le hx']
        simp
      _ ≤ ∫ x in (Metric.closedBall 0 R)ᶜ,
          Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) * ‖F (σ k) x‖ ^ 2 := by
        apply integral_mono_ae hlocal.restrict hik.restrict
        filter_upwards with x
        exact hpoint x
      _ ≤ η := hk
  have hconv (n : ℕ) : Tendsto (fun k => ∫ x, tent n x * ((1 - tent R x) *
      (Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) * ‖F (σ k) x‖ ^ 2))) atTop
      (𝓝 (∫ x, f n x)) := by
    let ψ : Space → ℝ := fun x => tent n x * ((1 - tent R x) *
      Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)))
    have hc := tendsto_weighted_norm_sq hF hΛ lim harm θ (ψ := ψ)
      ((tent_continuous n).mul ((continuous_const.sub (tent_continuous R)).mul
        (gaussian_continuous b)))
      ((tent_compact (Nat.cast_nonneg n)).mul_right)
    simpa only [ψ, f, H, G, Pi.mul_apply, mul_assoc] using hc
  have hupper' (n : ℕ) : (∫ x, f n x) ≤ η := by
    apply le_of_tendsto (hconv n)
    exact hupper n
  apply le_of_tendsto (integral_tendsto_of_tendsto_of_monotone hfint hHint hmono htend)
  exact Filter.Eventually.of_forall hupper'

theorem tangentKernel_gauss {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {F : ℕ → Space → H} {ℓ : ℝ} (hF : TangentData F ℓ)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) {Λ : (Space → ℂ) → (Space → ℂ) → ℂ} (hΛ : IsTangentForm Λ)
    (lim : ∀ φ h, IsTest φ → IsTest h → Tendsto (fun k => pairForm (F (σ k)) φ h) atTop (𝓝 (Λ φ h)))
    (harm : ∀ φ h, IsTest φ → IsTest h → Λ (Δ φ) h = 0 ∧ Λ φ (Δ h) = 0) (θ : Mollifier) :
    ∀ b > (0 : ℝ), ∫ ξ, Real.exp (-‖ξ‖ ^ 2 / (2 * b ^ 2)) * (tangentKernel θ Λ ξ ξ).re = b ^ (3 + 2 * ℓ) := by
  intro b hb
  let G := fun x => Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) * (tangentKernel θ Λ x x).re
  let L := b ^ (3 + 2 * ℓ)
  obtain ⟨hGint, -⟩ := gaussian_diagonal_cutoffs hF hσ hΛ lim harm θ hb
  apply eq_of_dist_eq_zero
  apply le_antisymm ?_ dist_nonneg
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [zero_add]
  obtain ⟨R, hR, htail⟩ := gaussian_tail_eventually hF hb (show 0 < ε / 4 by positivity)
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have htailσ := hσ.tendsto_atTop.eventually htail
  have hDtail := diagonal_gaussian_tail_bound hF hσ hΛ lim harm θ hb hR0
    (show 0 < ε / 4 by positivity) (htailσ.mono (fun _ h => h.le))
  let E := ∫ x, tent R x * G x
  let B := fun k => ∫ x, tent R x *
    (Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) * ‖F (σ k) x‖ ^ 2)
  have hconvB : Tendsto B atTop (𝓝 E) := by
    have hc := tendsto_weighted_norm_sq hF hΛ lim harm θ
      ((tent_continuous R).mul (gaussian_continuous b)) (tent_compact hR0).mul_right
    simpa only [B, E, G, Pi.mul_apply, mul_assoc] using hc
  have hconvA : Tendsto (fun k => ∫ x,
      Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) * ‖F (σ k) x‖ ^ 2) atTop (𝓝 L) := by
    simpa only [L, Function.comp_def] using (hF.gauss b hb).comp hσ.tendsto_atTop
  have hcutDint : Integrable (fun x => tent R x * G x) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (tent_continuous R).mul ((gaussian_continuous b).mul
        (tangentKernel_diagonal_continuous hΛ θ))
    · exact (tent_compact hR0).mul_right
  have hDE : dist (∫ x, G x) E ≤ ε / 4 := by
    have hdiff : (∫ x, G x) - E = ∫ x, (1 - tent R x) * G x := by
      dsimp [E]
      rw [← integral_sub hGint hcutDint]
      apply integral_congr_ae
      filter_upwards with x
      ring
    have hnonneg : 0 ≤ ∫ x, (1 - tent R x) * G x := by
      apply integral_nonneg
      intro x
      exact mul_nonneg (by linarith [tent_le_one R x])
        (mul_nonneg (Real.exp_pos _).le (hΛ.pos (θ.test x) (θ.test_isTest x)).2)
    rw [Real.dist_eq, hdiff, abs_of_nonneg hnonneg]
    exact hDtail
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hconvA) (ε / 4) (by positivity)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hconvB) (ε / 4) (by positivity)
  obtain ⟨N₃, hN₃⟩ := htailσ.exists_forall_of_atTop
  obtain ⟨N₄, hN₄⟩ := (hσ.tendsto_atTop.eventually
    (eventually_integrable_gaussian hF hb)).exists_forall_of_atTop
  let N := max N₁ (max N₂ (max N₃ N₄))
  have hN : N₁ ≤ N := le_max_left _ _
  have hN2 : N₂ ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have hN3 : N₃ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hN4 : N₄ ≤ N := (le_max_right N₃ N₄).trans
    ((le_max_right N₂ (max N₃ N₄)).trans (le_max_right N₁ (max N₂ (max N₃ N₄))))
  have hk := hN₁ N hN
  have hbk := hN₂ N hN2
  have htk := hN₃ N hN3
  have hik := hN₄ N hN4
  have hcutFint : Integrable (fun x => tent R x *
      (Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) * ‖F (σ N) x‖ ^ 2)) := by
    have hmeas : AEStronglyMeasurable (fun x => tent R x *
        (Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) * ‖F (σ N) x‖ ^ 2)) :=
      (tent_continuous R).aestronglyMeasurable.mul
        ((gaussian_continuous b).aestronglyMeasurable.mul ((hF.meas _).norm.pow 2))
    apply hik.mono' hmeas
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (tent_nonneg _ _) (by positivity))]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (tent_le_one R x)
      (show 0 ≤ Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) * ‖F (σ N) x‖ ^ 2 by positivity)
  have hBA : dist (∫ x, Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) * ‖F (σ N) x‖ ^ 2)
      (B N) ≤ ε / 4 := by
    have hdiff : (∫ x, Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) * ‖F (σ N) x‖ ^ 2) - B N =
        ∫ x in (Metric.closedBall 0 R)ᶜ, (1 - tent R x) *
          (Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) * ‖F (σ N) x‖ ^ 2) := by
      dsimp [B]
      rw [← integral_sub hik hcutFint]
      have hset : (∫ x in (Metric.closedBall 0 R)ᶜ,
          Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) * ‖F (σ N) x‖ ^ 2 -
            tent R x * (Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) * ‖F (σ N) x‖ ^ 2)) =
          ∫ x, Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) * ‖F (σ N) x‖ ^ 2 -
            tent R x * (Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) * ‖F (σ N) x‖ ^ 2) := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        have hx' : ‖x‖ ≤ R := by simpa using hx
        rw [tent_one_of_norm_le hx']
        ring
      rw [← hset]
      apply integral_congr_ae
      filter_upwards with x
      ring
    have hnonneg : 0 ≤ ∫ x in (Metric.closedBall 0 R)ᶜ, (1 - tent R x) *
        (Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) * ‖F (σ N) x‖ ^ 2) := by
      apply integral_nonneg
      intro x
      exact mul_nonneg (sub_nonneg.mpr (tent_le_one R x)) (by positivity)
    rw [Real.dist_eq, hdiff, abs_of_nonneg hnonneg]
    apply le_trans _ htk.le
    have houtInt : Integrable (fun x => (1 - tent R x) *
        (Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) * ‖F (σ N) x‖ ^ 2))
        (volume.restrict (Metric.closedBall 0 R)ᶜ) := by
      apply ((hik.sub hcutFint).restrict).congr
      filter_upwards with x
      change Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) * ‖F (σ N) x‖ ^ 2 -
        tent R x * (Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) * ‖F (σ N) x‖ ^ 2) =
        (1 - tent R x) * (Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) * ‖F (σ N) x‖ ^ 2)
      ring
    apply integral_mono_ae houtInt hik.restrict
    filter_upwards with x
    have hq : 0 ≤ Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) * ‖F (σ N) x‖ ^ 2 := by positivity
    have hfac : 1 - tent R x ≤ 1 := sub_le_self 1 (tent_nonneg R x)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hfac hq
  have hEB : dist E (B N) < ε / 4 := by
    rw [dist_comm]
    exact hbk
  have hBA' : dist (B N) (∫ x, Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) * ‖F (σ N) x‖ ^ 2) ≤
      ε / 4 := by
    rw [dist_comm]
    exact hBA
  change dist (∫ x, G x) L ≤ ε
  calc
    _ ≤ dist (∫ x, G x) E + dist E (B N) + dist (B N) L := dist_triangle4 _ _ _ _
    _ ≤ dist (∫ x, G x) E + dist E (B N) +
        (dist (B N) (∫ x, Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) * ‖F (σ N) x‖ ^ 2) +
          dist (∫ x, Real.exp (-‖x‖ ^ 2 / (2 * b ^ 2)) * ‖F (σ N) x‖ ^ 2) L) :=
      add_le_add (le_refl _) (dist_triangle _ _ _)
    _ ≤ ε / 4 + ε / 4 + (ε / 4 + ε / 4) :=
      add_le_add (add_le_add hDE hEB.le) (add_le_add hBA' hk.le)
    _ = ε := by ring

end ThermalCrystals.Ground.HarmonicTangent
