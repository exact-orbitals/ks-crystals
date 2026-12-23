module

public import ThermalCrystals.Ground.AnnularMomentBound
public import ThermalCrystals.Ground.AnnularMomentDerivative
public import ThermalCrystals.Ground.AnnularEnergy
public import ThermalCrystals.Ground.LimitGaussianMass
public import ThermalCrystals.Ground.LimitMassComparison

/-!
# Transport of an annular moment to smaller radii

The pairing bound for `t ∂ₜ u(t)` is integrated in `dt / t`. The pairing of the inner moment
`u(r)` with the outer moment `u(s)` differs from `‖u(s)‖²` by a small multiple of the normalized
limit mass at `s`, uniformly in the inner radius `r ≤ s`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped InnerProductSpace

namespace ThermalCrystals.Ground


/-- If `|⟪v, t u'(t)⟫| ≤ P √(t / s) + Q t` on `[r, s]`, then
`|⟪v, u(s) - u(r)⟫| ≤ 2 P + Q s`. -/
theorem norm_inner_sub_le_of_log_deriv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {u D : ℝ → H} {v : H} {P Q r s : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hr : 0 < r) (hrs : r ≤ s)
    (hu : ∀ t ∈ Icc r s, HasDerivAt u (D t) t)
    (hb : ∀ t ∈ Icc r s, ‖⟪v, t • D t⟫_ℂ‖ ≤ P * Real.sqrt (t / s) + Q * t) :
    ‖⟪v, u s - u r⟫_ℂ‖ ≤ 2 * P + Q * s := by
  have hs : 0 < s := hr.trans_le hrs
  have hf : ∀ t ∈ Icc r s, HasDerivAt (fun t => ⟪v, u t - u r⟫_ℂ) ⟪v, D t⟫_ℂ t := fun t ht =>
    ((hasDerivAt_const t v).inner ℂ ((hu t ht).sub_const (u r))).congr_deriv (by simp)
  have hB : ∀ t ∈ Icc r s, HasDerivAt (fun t => 2 * P * (Real.sqrt t / Real.sqrt s) + Q * t)
      (P / (Real.sqrt t * Real.sqrt s) + Q) t := fun t ht => by
    have ht0 : 0 < t := hr.trans_le ht.1
    refine ((((Real.hasDerivAt_sqrt ht0.ne').div_const _).const_mul (2 * P)).add
      ((hasDerivAt_id' t).const_mul Q)).congr_deriv ?_
    have := Real.sqrt_pos.2 ht0
    have := Real.sqrt_pos.2 hs
    field_simp
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hf t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp only [sub_self, inner_zero_right, norm_zero]; positivity)
    (fun t ht => (hB t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hB t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => ?_) (right_mem_Icc.2 hrs)
  · refine h.trans_eq ?_
    rw [div_self (Real.sqrt_pos.2 hs).ne', mul_one]
  · have ht0 : 0 < t := hr.trans_le ht.1
    have h1 := hb t (Ico_subset_Icc_self ht)
    rw [inner_smul_right_eq_smul, norm_smul, Real.norm_of_nonneg ht0.le, mul_comm,
      ← le_div_iff₀ ht0] at h1
    refine h1.trans_eq ?_
    rw [Real.sqrt_div ht0.le]
    have h2 := Real.sqrt_pos.2 ht0
    have h3 := Real.sqrt_pos.2 hs
    field_simp
    linear_combination P * Real.mul_self_sqrt ht0.le

variable {Λ : Lattice} {M : NeutralMotif Λ}

/-- The normalized energies are eventually bounded on a fixed range of radii, and small at a
small fixed radius. -/
theorem heldEnergy_bounds
    {c : Phys} {ρ : ℝ} (hρ : 0 < ρ) (hsep : ChartSeparated M c ρ)
    (G : GroundSequence M) (hanc : G.Anchored c (ρ / 96)) {n : Cell → ℝ}
    (hn : TendstoUniformly G.density n atTop) {ℓ : ℝ}
    (hℓ : Tendsto (frequency (densityGaussMass Λ n c)) (𝓝[>] 0) (𝓝 ℓ)) {K : ℝ}
    (hK : heldNucleusConst / ρ ^ 2 ≤ K) :
    (∃ e₀ ≥ (0 : ℝ), ∃ r₀ > (0 : ℝ), ∀ᶠ j in atTop, ∀ t, 0 < t → t ≤ r₀ →
      0 ≤ G.heldEnergy c ρ K j t ∧ G.heldEnergy c ρ K j t ≤ e₀) ∧
    ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ᶠ j in atTop, G.heldEnergy c ρ K j s ≤ ε := by
  obtain ⟨κ, hκ, C₀, hC₀, Q, hQ, r₂, hr₂, hev⟩ :=
    annularMoment_energy_facts c ρ hρ hsep G hanc K hK
  obtain ⟨Nstar, hN, r₁, hr₁, m₀, -, hF⟩ := frequency_bounded M c ρ hρ hsep G hanc
  have hQκ : 0 < Q / κ := div_pos hQ hκ
  refine ⟨⟨Q / κ * (Nstar + 3 / 2 + C₀ * r₂), by positivity, min (r₁ / 2) (r₂ / 2), by positivity,
    ?_⟩, fun ε hε => ?_⟩
  · filter_upwards [hev, hF] with j hj hjF t ht htr
    have h1 : t ≤ r₁ / 2 := htr.trans (min_le_left _ _)
    have h2 : t ≤ r₂ / 2 := htr.trans (min_le_right _ _)
    refine ⟨hj.1 t ht (by linarith), (hj.2.1 t ht (by linarith)).trans ?_⟩
    have h3 := hjF.1 (2 * t) (by linarith) (by linarith)
    have h4 : 0 ≤ G.freq c j t + 3 / 2 :=
      (G.ensemble j).frequency_add_nonneg c ht
    have h5 : C₀ * t ≤ C₀ * r₂ := mul_le_mul_of_nonneg_left (by linarith) hC₀
    exact mul_le_mul_of_nonneg_left (by linarith) hQκ.le
  · have hcont : Continuous n := limit_density_continuous hn
    have hfreq : ∀ t, 0 < t →
        Tendsto (fun j => G.freq c j t) atTop (𝓝 (frequency (densityGaussMass Λ n c) t)) :=
      fun t ht => tendsto_freq G c hcont hn ht
        ((div_pos_iff_of_pos_right (pow_pos ht _)).mp
          (limitMassQuotient_pos c ρ hρ hsep G hanc hn 0 t ht))
    have hid : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hdouble : Tendsto (fun s : ℝ => 2 * s) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨by simpa using hid.const_mul 2, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact mul_pos two_pos (mem_Ioi.1 hs)
    have hlim : Tendsto (fun s => Q / κ * (frequency (densityGaussMass Λ n c) (2 * s) -
        frequency (densityGaussMass Λ n c) s + C₀ * s)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (((hℓ.comp hdouble).sub hℓ).add (hid.const_mul C₀)).const_mul (Q / κ)
    filter_upwards [hlim.eventually_lt_const hε, self_mem_nhdsWithin,
      Ioo_mem_nhdsGT (half_pos hr₂)] with s hs hs0 hsr
    have hs0' : 0 < s := hs0
    have hj := ((((hfreq (2 * s) (by linarith)).sub (hfreq s hs0')).add_const
      (C₀ * s)).const_mul (Q / κ)).eventually_lt_const hs
    filter_upwards [hev, hj] with j hj1 hj2
    exact (hj1.2.1 s hs0' (by linarith [hsr.2])).trans hj2.le

/-- For a degree `d ≤ ℓ`, the normalized masses on `[r, s]` are eventually at most a fixed
multiple of the limit mass at the outer radius `s`. -/
theorem massQuotient_le_limit
    {c : Phys} {ρ : ℝ} (hρ : 0 < ρ) (hsep : ChartSeparated M c ρ)
    (G : GroundSequence M) (hanc : G.Anchored c (ρ / 96)) {n : Cell → ℝ}
    (hn : TendstoUniformly G.density n atTop) {ℓ : ℝ}
    (hℓ : Tendsto (frequency (densityGaussMass Λ n c)) (𝓝[>] 0) (𝓝 ℓ)) :
    ∃ B > (0 : ℝ), ∃ r₀ > (0 : ℝ), ∀ d : ℕ, (d : ℝ) ≤ ℓ → ∀ r s, 0 < r → r ≤ s → s ≤ r₀ →
      ∀ᶠ j in atTop, ∀ t ∈ Icc r s,
        G.massQuotient c d j t ≤ B * limitMassQuotient Λ n c d s := by
  obtain ⟨C, hC, r₀, hr₀, hmass⟩ := limitMassQuotient_le hρ hsep G hanc hn hℓ
  refine ⟨Real.exp (C * r₀) + 1, by positivity, r₀, hr₀, fun d hd r s hr hrs hs => ?_⟩
  have hs0 : 0 < s := hr.trans_le hrs
  have hA0 : 0 < limitMassQuotient Λ n c d s :=
    limitMassQuotient_pos c ρ hρ hsep G hanc hn d s hs0
  filter_upwards [massQuotient_uniform hn (c := c) (m := d) hr hrs hA0] with j hj t ht
  have ht0 : 0 < t := hr.trans_le ht.1
  have h1 : (t / s) ^ (2 * (ℓ - d)) ≤ 1 :=
    Real.rpow_le_one (div_pos ht0 hs0).le ((div_le_one hs0).2 ht.2) (by linarith)
  have h2 : Real.exp (C * s) ≤ Real.exp (C * r₀) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs hC)
  have h3 : Real.exp (C * s) * (t / s) ^ (2 * (ℓ - d)) ≤ Real.exp (C * r₀) * 1 :=
    mul_le_mul h2 h1 (Real.rpow_nonneg (div_pos ht0 hs0).le _) (Real.exp_pos _).le
  have h4 := mul_le_mul_of_nonneg_right h3 hA0.le
  have h5 := hmass d t s ht0 ht.2 hs
  have h6 := (abs_lt.1 (hj t ht)).2
  linarith

/-- The annular moments of a degree `m ≤ ℓ` at an inner radius are eventually bounded by the
limit mass at the outer radius. -/
theorem annularMoment_sq_le_limit
    {c : Phys} {ρ : ℝ} (hρ : 0 < ρ) (hsep : ChartSeparated M c ρ)
    (G : GroundSequence M) (hanc : G.Anchored c (ρ / 96)) {n : Cell → ℝ}
    (hn : TendstoUniformly G.density n atTop) {ℓ : ℝ}
    (hℓ : Tendsto (frequency (densityGaussMass Λ n c)) (𝓝[>] 0) (𝓝 ℓ)) {m : ℕ} (hm : (m : ℝ) ≤ ℓ)
    {η : ℝ → ℝ} {r₁ r₂ : ℝ} (hη : OneHoleAnnularProfile η r₁ r₂) (a : Fin (2 * m + 1)) :
    ∃ K > (0 : ℝ), ∃ r₀ > (0 : ℝ), ∀ r s, 0 < r → r ≤ s → s ≤ r₀ → ∀ᶠ j in atTop,
      ‖oneHoleAnnularMoment (G.ensemble j) c m η a r‖ ^ 2 ≤ K * limitMassQuotient Λ n c m s := by
  obtain ⟨B, hB, r₀, hr₀, hmass⟩ := massQuotient_le_limit hρ hsep G hanc hn hℓ
  set Q := (∫ x in ball (0 : Phys) r₂, ‖oneHoleAnnularTest m η a x‖ ^ 2) * Real.exp (r₂ ^ 2 / 2)
  have hQ : 0 ≤ Q := mul_nonneg (integral_nonneg fun _ => sq_nonneg _) (Real.exp_pos _).le
  refine ⟨(Q + 1) * B, by positivity, r₀, hr₀, fun r s hr hrs hs => ?_⟩
  filter_upwards [hmass m hm r s hr hrs hs] with j hj
  have h1 := hj r ⟨le_rfl, hrs⟩
  have h2 : 0 ≤ G.massQuotient c m j r := div_nonneg (G.mass_pos c j hr).le (by positivity)
  calc _ ≤ Q * (G.mass c j r) * (r ^ (2 * m + 3))⁻¹ :=
        oneHoleAnnularMoment_sq_le (G.ensemble j) c m hη a hr
    _ = Q * G.massQuotient c m j r := by
        rw [GroundSequence.massQuotient, add_comm 3, div_eq_mul_inv, mul_assoc]
    _ ≤ (Q + 1) * (B * limitMassQuotient Λ n c m s) :=
        mul_le_mul (by linarith) h1 h2 (by positivity)
    _ = _ := by ring

/-- **Transport to an inner radius.** For a degree `m ≤ ℓ` and every small fixed outer radius
`s`, the pairing `⟪u(s), u(r)⟫` differs from `‖u(s)‖²` by at most `ε A(s)`, for each inner radius
`r ≤ s` and all large members of the sequence. -/
theorem annularMoment_transport
    {c : Phys} {ρ : ℝ} (hρ : 0 < ρ) (hsep : ChartSeparated M c ρ)
    (G : GroundSequence M) (hanc : G.Anchored c (ρ / 96)) {n : Cell → ℝ}
    (hn : TendstoUniformly G.density n atTop) {ℓ : ℝ}
    (hℓ : Tendsto (frequency (densityGaussMass Λ n c)) (𝓝[>] 0) (𝓝 ℓ)) {m : ℕ} (hm : (m : ℝ) ≤ ℓ)
    {η : ℝ → ℝ} {r₁ r₂ : ℝ} (hη : OneHoleAnnularProfile η r₁ r₂) (a : Fin (2 * m + 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ r, 0 < r → r ≤ s → ∀ᶠ j in atTop,
      ‖⟪oneHoleAnnularMoment (G.ensemble j) c m η a s,
        oneHoleAnnularMoment (G.ensemble j) c m η a s -
          oneHoleAnnularMoment (G.ensemble j) c m η a r⟫_ℂ‖ ≤ ε * limitMassQuotient Λ n c m s := by
  obtain ⟨C, hC, r₃, hr₃, hpair⟩ :=
    exists_annularMoment_pairing_bound hρ hsep G hanc hη a
  obtain ⟨B, hB0, r₄, hr₄, hmass⟩ := massQuotient_le_limit hρ hsep G hanc hn hℓ
  obtain ⟨⟨e₀, he₀, r₅, hr₅, hbd⟩, hsmall⟩ :=
    heldEnergy_bounds hρ hsep G hanc hn hℓ le_rfl
  -- the outer energy that is allowed
  set q := ε / (4 * (C * B + 1)) with hq
  have hq0 : 0 < q := by positivity
  have hqB : C * B * q ≤ ε / 4 := by
    rw [hq, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_nonneg hC hB0.le]
  filter_upwards [hsmall (q ^ 2 / (e₀ + 1)) (by positivity), self_mem_nhdsWithin,
    Ioo_mem_nhdsGT (lt_min (lt_min hr₃ hr₄) (lt_min hr₅ hq0))] with s hs hs0 hsr r hr hrs
  have hs0' : 0 < s := hs0
  have hsr3 : s ≤ r₃ := hsr.2.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hsr4 : s ≤ r₄ := hsr.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hsr5 : s ≤ r₅ := hsr.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsq : s ≤ q := hsr.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  set A := limitMassQuotient Λ n c m s with hA
  have hA0 : 0 < A := limitMassQuotient_pos c ρ hρ hsep G hanc hn m s hs0'
  filter_upwards [hs, hpair, hbd, hmass m hm r s hr hrs hsr4] with j hjs hjp hjb hmassj
  have hsqrtA : ∀ t ∈ Icc r s,
      Real.sqrt (G.massQuotient c m j t * G.massQuotient c m j s) ≤ B * A := fun t ht => by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [sq]
    exact mul_le_mul (hmassj t ht) (hmassj s ⟨hrs, le_rfl⟩)
      (div_nonneg (G.mass_pos c j hs0').le (by positivity)) (by positivity)
  have hsqrte : ∀ t ∈ Icc r s, Real.sqrt
      (G.heldEnergy c ρ (heldNucleusConst / ρ ^ 2) j t *
        G.heldEnergy c ρ (heldNucleusConst / ρ ^ 2) j s) ≤ q := fun t ht => by
    have ht0 : 0 < t := hr.trans_le ht.1
    refine Real.sqrt_le_iff.2 ⟨hq0.le, ?_⟩
    refine (mul_le_mul (hjb t ht0 (ht.2.trans hsr5)).2 hjs (hjb s hs0' hsr5).1 he₀).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg q]
  choose! D hD hDb using fun t (ht : t ∈ Icc r s) => hjp t s (hr.trans_le ht.1) ht.2 hsr3
  refine (norm_inner_sub_le_of_log_deriv (P := C * (B * A) * q) (Q := C * (B * A)) (by positivity)
    (by positivity) hr hrs hD fun t ht => (hDb t ht).trans ?_).trans ?_
  · have ht0 : 0 < t := hr.trans_le ht.1
    calc _ ≤ C * (B * A * (Real.sqrt (t / s) * q + t)) := by
          gcongr
          · exact hsqrtA t ht
          · exact hsqrte t ht
      _ = _ := by ring
  · have h1 : C * (B * A) * s ≤ C * (B * A) * q := mul_le_mul_of_nonneg_left hsq (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hqB hA0.le]

end ThermalCrystals.Ground
