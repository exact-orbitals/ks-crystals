module

public import ThermalCrystals.Ground.AnnularMomentTransport
public import ThermalCrystals.Ground.GaussianMassLimit
public import ThermalCrystals.Ground.AnnularMomentProfile
public import ThermalCrystals.Ground.FrequencyBounds
public import ThermalCrystals.Ground.AnnularMomentCutoff
public import ThermalCrystals.Ground.AnnularHarmonicDetection
public import ThermalCrystals.Ground.OneHoleHarmonicTrace

/-!
# One masked trace survives

Let the densities of a ground sequence converge uniformly, and let `ℓ` be the limit frequency at an
anchored centre `c`. A finite list of annular tests of degrees `d ≤ ⌊ℓ⌋` detects the column at every
small outer radius, so one test does so infinitely often. The transport to inner radii, the mask
loss at the outer radius and the averaged traces give a masked trace of that degree which stays
away from zero (`exists_frequently_maskedTrace_ge`). The masked traces of a degree whose normalized
limit mass vanishes at the centre tend to zero (`oneHoleMaskedTrace_tendsto_zero`).
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped InnerProductSpace ContDiff ComplexConjugate

namespace ThermalCrystals.Ground

open Interacting

/-- The sharp mask is symmetric. -/
theorem inner_oneHoleMask_left (S : Lattice) (n : ℕ) (z : Cell) (δ : ℝ) (u v : ColumnSpace S n) :
    ⟪oneHoleMask S n z δ u, v⟫_ℂ = ⟪u, oneHoleMask S n z δ v⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [oneHoleMask_coe S n z δ u, oneHoleMask_coe S n z δ v] with p hu hv
  rw [hu, hv]
  simp only [oneHoleComplexSymbol, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

/-- If `⟪x, y⟫` is within `L / 4` of `‖x‖² ≥ L` and the symmetric operator `b` changes `x` by
little, then `b y` is bounded below. -/
theorem norm_ge_of_inner_close {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {b : H → H} (hb : ∀ u v, ⟪b u, v⟫_ℂ = ⟪u, b v⟫_ℂ) {x y : H} {L K : ℝ} (hK : 0 < K)
    (hx : L ≤ ‖x‖ ^ 2) (hxK : ‖x‖ ≤ K) (hyK : ‖y‖ ≤ K) (hxy : ‖⟪x, x - y⟫_ℂ‖ ≤ L / 4)
    (hbx : ‖x - b x‖ ≤ L / (4 * K)) : L / (2 * K) ≤ ‖b y‖ := by
  have h1 : ⟪x, x⟫_ℂ = ⟪x, x - y⟫_ℂ + ⟪x - b x, y⟫_ℂ + ⟪x, b y⟫_ℂ := by
    rw [inner_sub_right, inner_sub_left, hb]
    ring
  have h2 : ‖⟪x, x⟫_ℂ‖ = ‖x‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    simp
  have h3 := (congrArg norm h1).trans_le (norm_add₃_le)
  rw [h2] at h3
  have h4 : ‖⟪x - b x, y⟫_ℂ‖ ≤ L / 4 := by
    refine (norm_inner_le_norm _ _).trans ((mul_le_mul hbx hyK (norm_nonneg _)
      ((norm_nonneg _).trans hbx)).trans_eq ?_)
    field_simp
  have h5 : ‖⟪x, b y⟫_ℂ‖ ≤ K * ‖b y‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hxK (norm_nonneg _))
  rw [div_le_iff₀ (by positivity)]
  linarith

variable {Λ : Lattice} {M : NeutralMotif Λ}

/-- Rescaling the radial factors to the unit ball: the detecting tests may be taken with
annular profiles. -/
theorem exists_annularProfile_signal
    {c : Phys} {ρ : ℝ} (hρ : 0 < ρ) (hsep : ChartSeparated M c ρ)
    (G : GroundSequence M) (hanc : G.Anchored c (ρ / 96)) {n : Cell → ℝ}
    (hn : TendstoUniformly G.density n atTop) {ℓ : ℝ}
    (hℓ : Tendsto (frequency (densityGaussMass Λ n c)) (𝓝[>] 0) (𝓝 ℓ)) :
    ∃ (r₁ r₂ : ℝ) (N : ℕ) (η : Fin N → ℝ → ℝ), (∀ i, OneHoleAnnularProfile (η i) r₁ r₂) ∧
      ∃ c₀ > (0 : ℝ), ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ᶠ j in atTop,
        ∃ (i : Fin N) (d : ℕ) (a : Fin (2 * d + 1)), d ≤ ⌊ℓ⌋₊ ∧
          c₀ * Real.sqrt (G.massQuotient c d j s) ≤ ‖G.annularMoment c d (η i) j a s‖ := by
  obtain ⟨r₁, r₂, N, μ, hr₁, hμ, c₀, hc₀, hsig⟩ :=
    exists_annularSignal hρ hsep G hanc hn hℓ
  obtain ⟨Nstar, hN, r₃, hr₃, m₀, -, hF⟩ := frequency_bounded M c ρ hρ hsep G hanc
  set B := max r₂ 1 with hB
  have hB1 : 1 ≤ B := le_max_right _ _
  have hB0 : 0 < B := one_pos.trans_le hB1
  set p := 3 + 2 * Nstar with hp
  -- the largest dilation factor of the degrees that occur
  set Q := B ^ (⌊ℓ⌋₊ + 3) * Real.sqrt (B ^ p) with hQ
  have hBp : 0 < B ^ p := Real.rpow_pos_of_pos hB0 p
  have hQ0 : 0 < Q := mul_pos (pow_pos hB0 _) (Real.sqrt_pos.2 hBp)
  refine ⟨r₁ / B, r₂ / B, N, fun i t => μ i (B * t), fun i => ⟨?_, ?_, div_pos hr₁ hB0,
    (div_le_one hB0).2 (le_max_left _ _)⟩, c₀ / Q, div_pos hc₀ hQ0, ?_⟩
  · exact (hμ i).1.comp (contDiff_const.mul contDiff_id)
  · refine (tsupport_comp_subset_preimage (μ i) (continuous_const.mul continuous_id)).trans ?_
    intro t ht
    have h := (hμ i).2 ht
    exact ⟨(div_le_iff₀' hB0).2 h.1, (le_div_iff₀' hB0).2 h.2⟩
  · have hscale : Tendsto (fun s : ℝ => s / B) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h : Tendsto (fun s : ℝ => s / B) (𝓝 0) (𝓝 (0 / B)) := tendsto_id.div_const B
        rw [zero_div] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact div_pos (mem_Ioi.1 hs) hB0
    filter_upwards [hscale.eventually hsig, self_mem_nhdsWithin, Ioo_mem_nhdsGT hr₃]
      with s hs hs0 hsr
    have hs0' : 0 < s := hs0
    have ht0 : 0 < s / B := div_pos hs0' hB0
    have hBs : B * (s / B) = s := mul_div_cancel₀ s hB0.ne'
    filter_upwards [hs, hF] with j hj hjF
    obtain ⟨i, d, a, hd, hj⟩ := hj
    refine ⟨i, d, a, hd, ?_⟩
    have hmass := hjF.2.1 (s / B) B ht0 hB1 (hBs.le.trans hsr.2.le)
    rw [hBs] at hmass
    have hmt := G.mass_pos c j ht0
    -- the normalized masses at the two radii
    have hA : G.massQuotient c d j s ≤ B ^ p * G.massQuotient c d j (s / B) := by
      unfold GroundSequence.massQuotient
      rw [← mul_div_assoc]
      refine div_le_div₀ (mul_nonneg hBp.le hmt.le) hmass (pow_pos ht0 _)
        (pow_le_pow_left₀ ht0.le (div_le_self hs0'.le hB1) _)
    have hmom' : ‖G.annularMoment c d (μ i) j a (s / B)‖ =
        B ^ (d + 3) * ‖G.annularMoment c d (fun t => μ i (B * t)) j a s‖ := by
      have h := oneHoleAnnularMoment_dilate (G.ensemble j) c d (μ i) a hB0 ht0
      rw [hBs] at h
      refine (congrArg norm h).trans ?_
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (pow_pos hB0 _).le]
      rfl
    rw [hmom'] at hj
    have h1 : Real.sqrt (G.massQuotient c d j s) ≤
        Real.sqrt (B ^ p) * Real.sqrt (G.massQuotient c d j (s / B)) := by
      rw [← Real.sqrt_mul hBp.le]
      exact Real.sqrt_le_sqrt hA
    have h2 : B ^ (d + 3) ≤ B ^ (⌊ℓ⌋₊ + 3) := pow_le_pow_right₀ hB1 (by omega)
    rw [div_mul_eq_mul_div, div_le_iff₀ hQ0]
    calc c₀ * Real.sqrt (G.massQuotient c d j s) ≤
          c₀ * Real.sqrt (G.massQuotient c d j (s / B)) * Real.sqrt (B ^ p) := by
          rw [mul_assoc, mul_comm (Real.sqrt (G.massQuotient c d j (s / B)))]
          exact mul_le_mul_of_nonneg_left h1 hc₀.le
      _ ≤ B ^ (⌊ℓ⌋₊ + 3) * ‖G.annularMoment c d (fun t => μ i (B * t)) j a s‖ *
          Real.sqrt (B ^ p) :=
          mul_le_mul_of_nonneg_right (hj.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)))
            (Real.sqrt_nonneg _)
      _ = _ := by rw [hQ]; ring

/-- The masked traces of a degree whose normalized limit mass vanishes at the centre tend to
zero, at every mask width. -/
theorem oneHoleMaskedTrace_tendsto_zero
    (G : GroundSequence M) {n : Cell → ℝ} (hn : TendstoUniformly G.density n atTop) {c : Phys}
    {ρ_c Z : ℝ} (hc : OneHoleCentre M c ρ_c Z) {d : ℕ}
    (hA : Tendsto (limitMassQuotient Λ n c d) (𝓝[>] 0) (𝓝 0)) {σ : ℝ} (hσ : 0 < σ)
    (a : Fin (2 * d + 1)) :
    Tendsto (fun j => ‖oneHoleMaskedTrace (G.ensemble j) c Z σ d a‖) atTop (𝓝 0) := by
  have hη : OneHoleAnnularProfile annularProfile (1 / 4) (3 / 4) :=
    ⟨annularProfile_contDiff, annularProfile_tsupport, by norm_num, by norm_num⟩
  obtain ⟨r₀, C₀, Cη, L₀, hr₀, -, -, hCη, hann⟩ :=
    oneHole_annular_moment_asymptotics M c ρ_c Z σ hc hσ d
      annularProfile _ _ hη
  have hI : 0 < radialNormalization d annularProfile := radialNormalization_annularProfile_pos d
  set I := radialNormalization d annularProfile
  set Q := (∫ x in ball (0 : Phys) (3 / 4), ‖oneHoleAnnularTest d annularProfile a x‖ ^ 2) *
    Real.exp ((3 / 4) ^ 2 / 2)
  have hQ : 0 ≤ Q := mul_nonneg (integral_nonneg fun _ => sq_nonneg _) (Real.exp_pos _).le
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- the inner radius
  set q := (I * ε / 4) ^ 2 / (Q + 1) with hq
  have hq0 : 0 < q := by positivity
  obtain ⟨r, hrA, hr⟩ := ((hA.eventually_lt_const hq0).and
    (Ioo_mem_nhdsGT (lt_min hr₀ (show 0 < I * ε / (4 * (Cη + 1)) by positivity)))).exists
  have hr0' : 0 < r := hr.1
  filter_upwards [G.size_tendsto.eventually_ge_atTop L₀,
    massQuotient_uniform hn (c := c) (m := d) hr0' le_rfl (sub_pos.2 hrA)] with j hL hj
  have hj' := (abs_lt.1 (hj r ⟨le_rfl, le_rfl⟩)).2
  have hsq : ‖oneHoleAnnularMoment (G.ensemble j) c d annularProfile a r‖ ^ 2 ≤
      (I * ε / 4) ^ 2 := by
    calc _ ≤ Q * (G.mass c j r) * (r ^ (2 * d + 3))⁻¹ :=
          oneHoleAnnularMoment_sq_le (G.ensemble j) c d hη a hr0'
      _ = Q * G.massQuotient c d j r := by
          rw [GroundSequence.massQuotient, add_comm 3, div_eq_mul_inv, mul_assoc]
      _ ≤ Q * q := mul_le_mul_of_nonneg_left (by linarith) hQ
      _ ≤ (Q + 1) * q := by linarith
      _ = _ := by rw [hq]; field_simp
  have hU := (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq
  have hsm := ((hann (G.size j) (G.size_pos j) hL (G.ensemble j) a).2.2 r
    ⟨hr0', hr.2.le.trans (min_le_left _ _)⟩).1
  have hmask : ∀ w, ‖oneHoleSmoothMask (Λ.supercell (G.size j) (G.size_pos j))
      (spectators M (G.size j)) (reducePosition (Λ.supercell (G.size j) (G.size_pos j)) c)
      (σ / (G.size j : ℝ)) w‖ ≤ ‖w‖ := fun w =>
    norm_oneHoleSmoothMask_apply_le _ _ _ _ _
  have herr : Cη * r ≤ I * ε / 4 := by
    have h1 : r ≤ I * ε / (4 * (Cη + 1)) := hr.2.le.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  set z := oneHoleMaskedTrace (G.ensemble j) c Z σ d a
  have h2 : I * ‖z‖ ≤ I * ε / 4 + I * ε / 4 := by
    calc I * ‖z‖ = ‖I • z‖ := by rw [norm_smul, Real.norm_of_nonneg hI.le]
      _ ≤ _ := norm_le_insert _ _
      _ ≤ _ := add_le_add ((hmask _).trans hU) (hsm.trans herr)
  have h3 : I * ‖z‖ < I * ε := by nlinarith [mul_pos hI hε]
  exact lt_of_mul_lt_mul_left h3 hI.le

/-- **One masked trace survives.** Some masked trace of a degree `d ≤ ℓ` stays away from zero
for infinitely many members of the sequence. -/
theorem exists_frequently_maskedTrace_ge
    {c : Phys} {ρ : ℝ} (hρ : 0 < ρ) (hsep : ChartSeparated M c ρ) (G : GroundSequence M)
    (hanc : G.Anchored c (ρ / 96)) {n : Cell → ℝ} (hn : TendstoUniformly G.density n atTop)
    {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ : Tendsto (frequency (densityGaussMass Λ n c)) (𝓝[>] 0) (𝓝 ℓ))
    {ρ_c Z : ℝ} (hc : OneHoleCentre M c ρ_c Z) :
    ∃ (d : ℕ) (a : Fin (2 * d + 1)), (d : ℝ) ≤ ℓ ∧ ∃ κ > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∃ᶠ j in atTop, κ ≤ ‖oneHoleMaskedTrace (G.ensemble j) c Z δ d a‖ := by
  obtain ⟨r₁, r₂, N, η, hη, c₀, hc₀, hsig⟩ :=
    exists_annularProfile_signal hρ hsep G hanc hn hℓ
  have hdeg : ∀ d : Fin (⌊ℓ⌋₊ + 1), ((d : ℕ) : ℝ) ≤ ℓ := fun d =>
    (Nat.cast_le.2 (Nat.lt_succ_iff.1 d.2)).trans (Nat.floor_le hℓ0)
  -- the outer radius, for the whole finite list
  have htransport := fun x : Fin N × (Σ d : Fin (⌊ℓ⌋₊ + 1), Fin (2 * (d : ℕ) + 1)) =>
    annularMoment_transport hρ hsep G hanc hn hℓ (hdeg x.2.1) (hη x.1) x.2.2
      (show 0 < c₀ ^ 2 / 8 by positivity)
  choose K hK r₃ hr₃ hbound using
    fun x : Fin N × (Σ d : Fin (⌊ℓ⌋₊ + 1), Fin (2 * (d : ℕ) + 1)) =>
      annularMoment_sq_le_limit hρ hsep G hanc hn hℓ (hdeg x.2.1) (hη x.1) x.2.2
  obtain ⟨s, hs, hst, hsr, hs1⟩ := (hsig.and ((eventually_all.2 htransport).and
    ((eventually_all.2 fun x => Ioo_mem_nhdsGT (hr₃ x)).and (Ioo_mem_nhdsGT one_pos)))).exists
  have hs0 : 0 < s := hs1.1
  -- the test that detects the column infinitely often
  obtain ⟨⟨i, d, a⟩, hx⟩ : ∃ x : Fin N × (Σ d : Fin (⌊ℓ⌋₊ + 1), Fin (2 * (d : ℕ) + 1)),
      ∃ᶠ j in atTop, c₀ * Real.sqrt (G.massQuotient c x.2.1 j s) ≤
        ‖G.annularMoment c x.2.1 (η x.1) j x.2.2 s‖ := by
    by_contra hno
    simp only [not_exists, not_frequently] at hno
    obtain ⟨j, ⟨i, d, a, hd, hj⟩, hj'⟩ := (hs.and (eventually_all.2 hno)).exists
    exact hj' ⟨i, ⟨d, Nat.lt_succ_of_le hd⟩, a⟩ hj
  replace hst := hst ⟨i, d, a⟩
  replace hbound := hbound ⟨i, d, a⟩
  replace hsr := (hsr ⟨i, d, a⟩).2.le
  replace hK := hK ⟨i, d, a⟩
  set K₀ := K ⟨i, d, a⟩
  simp only at hst hbound hx
  set A := limitMassQuotient Λ n c d s with hA
  have hA0 : 0 < A := limitMassQuotient_pos c ρ hρ hsep G hanc hn d s hs0
  set L := c₀ ^ 2 / 2 * A with hL
  have hL0 : 0 < L := by positivity
  set Q := Real.sqrt (K₀ * A) with hQ
  have hQ0 : 0 < Q := Real.sqrt_pos.2 (mul_pos hK hA0)
  -- the mask width
  obtain ⟨Cs, hCs, hloss⟩ := annularMoment_cutoff_loss G c d (hη i) hs0 hs1.2.le
  obtain ⟨δ, hδ, hδ0⟩ : ∃ δ : ℝ, Cs * (2 * δ) ^ (3 / 2 : ℝ) < (L / (4 * Q)) ^ 2 ∧ 0 < δ := by
    have hcont : Continuous fun δ : ℝ => Cs * (2 * δ) ^ (3 / 2 : ℝ) :=
      continuous_const.mul ((continuous_const.mul continuous_id).rpow_const
        fun _ => Or.inr (by norm_num))
    have h := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rw [mul_zero, Real.zero_rpow (by norm_num), mul_zero] at h
    exact ((h.eventually_lt_const (by positivity)).and self_mem_nhdsWithin).exists
  -- the inner radius
  obtain ⟨r₀, C₀, Cη, L₀, hr₀, -, -, hCη, hann⟩ :=
    oneHole_annular_moment_asymptotics M c ρ_c Z δ hc hδ0 d (η i)
      r₁ r₂ (hη i)
  set w := L / (2 * Q) with hw
  have hw0 : 0 < w := by positivity
  set r := min s (min r₀ (w / (2 * (Cη + 1)))) with hr
  have hr0 : 0 < r := lt_min hs0 (lt_min hr₀ (by positivity))
  have hrs : r ≤ s := min_le_left _ _
  have hrr : r ≤ r₀ := (min_le_right _ _).trans (min_le_left _ _)
  have herr : Cη * r ≤ w / 2 := by
    have h1 : r ≤ w / (2 * (Cη + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  set I := radialNormalization d (η i)
  refine ⟨d, a, hdeg d, w / (2 * (|I| + 1)), by positivity, δ, hδ0, ?_⟩
  refine (hx.and_eventually ((hst r hr0 hrs).and ((hbound r s hr0 hrs hsr).and
    ((hbound s s hs0 le_rfl hsr).and ((hloss a (2 * δ) (by positivity)).and
    ((massQuotient_uniform hn (c := c) (m := d) hs0 le_rfl (half_pos hA0)).and
      (G.size_tendsto.eventually_ge_atTop L₀))))))).mono ?_
  rintro j ⟨hj, hjt, hjr, hjs, hjm, hjA, hjL⟩
  set b := oneHoleMask (Λ.supercell (G.size j) (G.size_pos j)) (spectators M (G.size j))
    (greenProjection (Λ.supercell (G.size j) (G.size_pos j)) c) (2 * δ / (G.size j : ℝ)) with hb
  set z := oneHoleMaskedTrace (G.ensemble j) c Z δ d a with hz
  have hAj : A / 2 ≤ G.massQuotient c d j s := by
    have := (abs_lt.1 (hjA s ⟨le_rfl, le_rfl⟩)).1
    linarith
  have h1 : L ≤ ‖G.annularMoment c d (η i) j a s‖ ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) hj 2
    rw [mul_pow, Real.sq_sqrt ((half_pos hA0).le.trans hAj)] at h
    refine le_trans ?_ h
    rw [hL, div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hAj (sq_nonneg _)
  have h2 : w ≤ ‖b (G.annularMoment c d (η i) j a r)‖ :=
    norm_ge_of_inner_close (b := b) (inner_oneHoleMask_left _ _ _ _) hQ0 h1
      (Real.le_sqrt_of_sq_le hjs) (Real.le_sqrt_of_sq_le hjr)
      (hjt.trans_eq (by rw [hL]; ring))
      ((sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (hjm.trans hδ.le))
  have h3 : ‖b (G.annularMoment c d (η i) j a r) - I • b z‖ ≤ Cη * r := by
    have h := ((hann (G.size j) (G.size_pos j) hjL (G.ensemble j) a).2.2 r ⟨hr0, hrr⟩).2
    rw [hb, mul_div_assoc]
    exact h
  have h4 : ‖b z‖ ≤ ‖z‖ := (b.le_opNorm z).trans
    (mul_le_of_le_one_left (norm_nonneg _) (norm_oneHoleMask_le _ _ _ _))
  have h5 : w ≤ w / 2 + |I| * ‖z‖ := by
    have h := h2.trans ((norm_le_insert' _ (I • b z)).trans (add_comm _ _).le)
    rw [norm_smul, Real.norm_eq_abs] at h
    exact h.trans (add_le_add (h3.trans herr) (mul_le_mul_of_nonneg_left h4 (abs_nonneg _)))
  rw [div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg z]

end ThermalCrystals.Ground
