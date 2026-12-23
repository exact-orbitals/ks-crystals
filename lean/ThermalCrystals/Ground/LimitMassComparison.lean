module

public import ThermalCrystals.Ground.LimitGaussianMass

/-!
# The normalized Gaussian masses of the limit density near the centre

Let `A_d(r) = M(r) / r^(3 + 2 d)` for the Gaussian mass `M` of the limit density. If the frequency
of `M` tends to `ℓ` at zero, then `A_d(r) ≤ e^(C s) (r / s)^(2 (ℓ - d)) A_d(s)` for `0 < r ≤ s`,
because the frequency is nondecreasing up to a linear term.
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace ThermalCrystals.Ground


/-- If `N(t) + 3Ct` is nondecreasing and `N → m` at zero, then `N(t) ≥ m - 3Ct`. -/
theorem frequency_lower_of_mono {N : ℝ → ℝ} {m C r₀ : ℝ}
    (hdeg : Tendsto N (𝓝[>] 0) (𝓝 m))
    (hmono : ∀ r s : ℝ, 0 < r → r ≤ s → s ≤ r₀ →
      N r + 3 * C * r ≤ N s + 3 * C * s)
    {t : ℝ} (ht : 0 < t) (ht₀ : t ≤ r₀) : m - 3 * C * t ≤ N t := by
  have hzero : Tendsto (fun ε : ℝ => 3 * C * ε) (𝓝[>] 0) (𝓝 0) := by
    have h := ((continuous_const_mul (3 * C)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using h
  have hlim : Tendsto (fun ε : ℝ => N ε + 3 * C * ε) (𝓝[>] 0) (𝓝 m) := by
    simpa using hdeg.add hzero
  have hle : m ≤ N t + 3 * C * t := by
    apply le_of_tendsto hlim
    filter_upwards [Ioo_mem_nhdsGT ht] with ε hε
    exact hmono ε t hε.1 hε.2.le ht₀
  linarith

/-- If `ℓ - 3 C t ≤ N(t)` for the frequency `N` of `M`, then
`log (M(t) / t^(3 + 2 d)) - 2 (ℓ - d) log t + 6 C t` is nondecreasing. -/
theorem normalizedMass_le_of_frequency {M : ℝ → ℝ} {ℓ C r₀ : ℝ} (d : ℕ)
    (hM : ∀ t, 0 < t → DifferentiableAt ℝ M t) (hpos : ∀ t, 0 < t → 0 < M t)
    (hN : ∀ t, 0 < t → t ≤ r₀ → ℓ - 3 * C * t ≤ frequency M t) (hC : 0 ≤ C)
    {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ r₀) :
    M r / r ^ (3 + 2 * d) ≤
      Real.exp (6 * C * s) * (r / s) ^ (2 * (ℓ - d)) * (M s / s ^ (3 + 2 * d)) := by
  have hs0 : 0 < s := hr.trans_le hrs
  have hA : ∀ t, 0 < t → 0 < M t / t ^ (3 + 2 * d) := fun t ht =>
    div_pos (hpos t ht) (pow_pos ht _)
  set g : ℝ → ℝ := fun t =>
    Real.log (M t / t ^ (3 + 2 * d)) - 2 * (ℓ - d) * Real.log t + 6 * C * t with hg
  have hder : ∀ t, 0 < t →
      HasDerivAt g (2 * (frequency M t - d) / t - 2 * (ℓ - d) * t⁻¹ + 6 * C) t := by
    intro t ht
    have hm := (hM t ht).hasDerivAt
    have hlog := (hm.div (hasDerivAt_pow (3 + 2 * d) t) (pow_ne_zero _ ht.ne')).log (hA t ht).ne'
    have h1 : HasDerivAt (fun u => Real.log (M u / u ^ (3 + 2 * d)))
        (2 * (frequency M t - d) / t) t := by
      convert hlog using 1
      rw [frequency_eq hm (hpos t ht) ht]
      simp only [Pi.div_apply]
      field_simp [(hpos t ht).ne', pow_ne_zero _ ht.ne']
      push_cast
      rw [show 3 + 2 * d - 1 = 2 + 2 * d by omega]
      simp only [pow_add]
      ring
    have h2 := (h1.sub ((Real.hasDerivAt_log ht.ne').const_mul (2 * (ℓ - d)))).add
      ((hasDerivAt_id' t).const_mul (6 * C))
    exact h2.congr_deriv (by ring)
  have hmono : g r ≤ g s := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc r s)
      (fun t ht => (hder t (hr.trans_le ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => (hder t (hr.trans_le (interior_subset ht).1)).differentiableAt
        |>.differentiableWithinAt) (fun t ht => ?_) ⟨le_rfl, hrs⟩ ⟨hrs, le_rfl⟩ hrs
    have ht' := interior_subset ht
    have ht0 : 0 < t := hr.trans_le ht'.1
    rw [(hder t ht0).deriv]
    have h := hN t ht0 (ht'.2.trans hs)
    have e : 2 * (frequency M t - d) / t - 2 * (ℓ - d) * t⁻¹ + 6 * C =
        2 * (frequency M t - (ℓ - 3 * C * t)) / t := by
      field_simp
      ring
    rw [e]
    exact div_nonneg (by linarith) ht0.le
  have hpow : (r / s) ^ (2 * (ℓ - d)) =
      Real.exp (2 * (ℓ - d) * (Real.log r - Real.log s)) := by
    rw [Real.rpow_def_of_pos (div_pos hr hs0), Real.log_div hr.ne' hs0.ne', mul_comm]
  rw [hpow, ← Real.exp_add, ← Real.log_le_log_iff (hA r hr)
    (mul_pos (Real.exp_pos _) (hA s hs0)), Real.log_mul (Real.exp_ne_zero _) (hA s hs0).ne',
    Real.log_exp]
  simp only [hg] at hmono
  have : 0 ≤ C * r := mul_nonneg hC hr.le
  linarith

/-- **Decay of the normalized limit masses.** If the frequency of the limit density at an
anchored centre tends to `ℓ`, then `A_d(r) ≤ e^(C s) (r / s)^(2 (ℓ - d)) A_d(s)` for every degree
`d` and all small radii `r ≤ s`. -/
theorem limitMassQuotient_le {Λ : Lattice} {M : NeutralMotif Λ}
    {c : Phys} {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ChartSeparated M c ρ) (G : GroundSequence M) (hanc : G.Anchored c (ρ / 96))
    {n : Cell → ℝ} (hn : TendstoUniformly G.density n atTop) {ℓ : ℝ}
    (hℓ : Tendsto (frequency (densityGaussMass Λ n c)) (𝓝[>] 0) (𝓝 ℓ)) :
    ∃ C ≥ (0 : ℝ), ∃ r₀ > (0 : ℝ), ∀ (d : ℕ) (r s : ℝ), 0 < r → r ≤ s → s ≤ r₀ →
      limitMassQuotient Λ n c d r ≤
        Real.exp (C * s) * (r / s) ^ (2 * (ℓ - d)) * limitMassQuotient Λ n c d s := by
  obtain ⟨C, hC, r₁, hr₁, hD⟩ := frequency_deriv_lower
    M c ρ hρ hsep G hanc
  have hcont : Continuous n := limit_density_continuous hn
  have hpos : ∀ t, 0 < t → 0 < densityGaussMass Λ n c t := fun t ht =>
    (div_pos_iff_of_pos_right (pow_pos ht _)).mp
      (limitMassQuotient_pos c ρ hρ hsep G hanc hn 0 t ht)
  have hmono : ∀ r s : ℝ, 0 < r → r ≤ s → s ≤ min r₁ 1 →
      frequency (densityGaussMass Λ n c) r + 3 * C * r ≤
        frequency (densityGaussMass Λ n c) s + 3 * C * s := by
    intro r s hr hrs hs
    have hs0 := hr.trans_le hrs
    refine le_of_tendsto_of_tendsto
      ((tendsto_freq G c hcont hn hr (hpos r hr)).add_const _)
      ((tendsto_freq G c hcont hn hs0 (hpos s hs0)).add_const _) ?_
    filter_upwards [hD] with j hj
    exact freq_add_linear_mono G c j hC (min_le_left _ _) (min_le_right _ _) hj hr hrs hs
  refine ⟨6 * C, by positivity, min r₁ 1, lt_min hr₁ one_pos, fun d r s hr hrs hs => ?_⟩
  exact normalizedMass_le_of_frequency d
    (fun t ht => (hasDerivAt_densityGaussMass hcont c ht).differentiableAt) hpos
    (fun t ht hts => frequency_lower_of_mono hℓ hmono ht hts) hC hr hrs hs

/-- The normalized limit masses of a degree below the limit frequency vanish at the centre. -/
theorem limitMassQuotient_tendsto_zero {Λ : Lattice} {M : NeutralMotif Λ}
    {c : Phys} {ρ : ℝ} (hρ : 0 < ρ) (hsep : ChartSeparated M c ρ) (G : GroundSequence M)
    (hanc : G.Anchored c (ρ / 96)) {n : Cell → ℝ} (hn : TendstoUniformly G.density n atTop) {ℓ : ℝ}
    (hℓ : Tendsto (frequency (densityGaussMass Λ n c)) (𝓝[>] 0) (𝓝 ℓ)) {d : ℕ} (hd : (d : ℝ) < ℓ) :
    Tendsto (limitMassQuotient Λ n c d) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, -, s, hs, hle⟩ := limitMassQuotient_le hρ hsep G hanc hn hℓ
  have hp : 0 < 2 * (ℓ - d) := by linarith
  have hlim : Tendsto (fun r : ℝ => Real.exp (C * s) * (r / s) ^ (2 * (ℓ - d)) *
      limitMassQuotient Λ n c d s) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous fun r : ℝ => Real.exp (C * s) * (r / s) ^ (2 * (ℓ - d)) *
        limitMassQuotient Λ n c d s :=
      (continuous_const.mul ((continuous_id.div_const s).rpow_const
        fun _ => Or.inr hp.le)).mul continuous_const
    have h := hcont.tendsto 0
    simp only [zero_div, Real.zero_rpow hp.ne', mul_zero, zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact (limitMassQuotient_pos c ρ hρ hsep G hanc hn d r hr).le
  · filter_upwards [Ioo_mem_nhdsGT hs] with r hr
    exact hle d r s hr.1 hr.2.le le_rfl

end ThermalCrystals.Ground
