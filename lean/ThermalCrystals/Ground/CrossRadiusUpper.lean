import ThermalCrystals.Ground.CrossRadiusAssembly
import ThermalCrystals.Ground.FrequencyBounds

/-! # Upper comparison from the frequency lower bound -/

noncomputable section

open MeasureTheory Set Metric Filter Topology

namespace ThermalCrystals.Ground

open private freqAsm_deriv_lower from ThermalCrystals.Ground.FrequencyCeilingAssembly
open private freqLimit_tendsto_freq freqLimit_freq_mono
  from ThermalCrystals.Ground.FrequencyLimit

/-- Passing the smaller radius to zero in monotonicity of `N + 3Ct`
gives `N(t) ≥ m - 3Ct` when `N → m`. -/
theorem crossRadius_frequency_lower_of_mono {N : ℝ → ℝ} {m C r₀ : ℝ}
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

/-- If `N = frequency M` satisfies `m - 3Ct ≤ N(t)` on `(0,r₀]`,
then `log A + 6Ct` is nondecreasing and `A(r) ≤ exp(6Cr₀)A(s)`. -/
theorem crossRadius_upper_comparison_of_frequency {M : ℝ → ℝ} {m : ℕ} {C r₀ : ℝ}
    (hC : 0 ≤ C) (hM : ∀ t, 0 < t → DifferentiableAt ℝ M t)
    (hpos : ∀ t, 0 < t → 0 < M t)
    (hN : ∀ t, 0 < t → t ≤ r₀ → (m : ℝ) - 3 * C * t ≤ frequency M t)
    {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ r₀) :
    M r / r ^ (3 + 2 * m) ≤ Real.exp (6 * C * r₀) * (M s / s ^ (3 + 2 * m)) := by
  let A : ℝ → ℝ := fun t => M t / t ^ (3 + 2 * m)
  let f : ℝ → ℝ := fun t => Real.log (A t)
  have hAder : ∀ t : ℝ, 0 < t → HasDerivAt f
      (2 * (frequency M t - (m : ℝ)) / t) t := by
    intro t ht
    have hm := (hM t ht).hasDerivAt
    have hdiv := hm.div (hasDerivAt_pow (3 + 2 * m) t) (pow_ne_zero _ ht.ne')
    have hlog := hdiv.log (div_pos (hpos t ht) (pow_pos ht _)).ne'
    simp only [Pi.div_apply] at hdiv hlog
    change HasDerivAt (fun u => Real.log (M u / u ^ (3 + 2 * m))) _ t
    convert hlog using 1
    rw [frequency_eq hm (hpos t ht) ht]
    field_simp [(hpos t ht).ne', pow_ne_zero _ ht.ne']
    push_cast
    rw [show 3 + 2 * m - 1 = 2 + 2 * m by omega]
    simp only [pow_add]
    ring
  have hmono : f r + 6 * C * r ≤ f s + 6 * C * s := by
    have hg : ∀ t ∈ Icc r s, HasDerivAt (fun u => f u + 6 * C * u)
        (deriv (fun u => f u + 6 * C * u) t) t ∧ 0 ≤ deriv (fun u => f u + 6 * C * u) t := by
      intro t ht
      have ht0 : 0 < t := hr.trans_le ht.1
      have hts : t ≤ r₀ := ht.2.trans hs
      have hd := hAder t ht0
      have hsum := hd.add ((hasDerivAt_id' t).const_mul (6 * C))
      refine ⟨hsum.differentiableAt.hasDerivAt, ?_⟩
      change 0 ≤ deriv (f + fun y => 6 * C * y) t
      rw [hsum.deriv]
      have hn := hN t ht0 hts
      have hdiv : -6 * C ≤ 2 * (frequency M t - (m : ℝ)) / t := by
        apply (le_div_iff₀ ht0).2
        nlinarith
      linarith
    have hm := monotoneOn_of_deriv_nonneg (convex_Icc r s) (f := fun u => f u + 6 * C * u)
      (fun t ht => (hg t ht).1.continuousAt.continuousWithinAt)
      (fun t ht => (hg t (interior_subset ht)).1.differentiableAt.differentiableWithinAt)
      (fun t ht => (hg t (interior_subset ht)).2)
    exact hm ⟨le_rfl, hrs⟩ ⟨hrs, le_rfl⟩ hrs
  have hAr : 0 < A r := div_pos (hpos r hr) (pow_pos hr _)
  have hs0 : 0 < s := hr.trans_le hrs
  have hAs : 0 < A s := div_pos (hpos s hs0) (pow_pos hs0 _)
  have hmain : A r ≤ Real.exp (6 * C * (s - r)) * A s := by
    rw [← Real.log_le_log_iff hAr (mul_pos (Real.exp_pos _) hAs),
      Real.log_mul (Real.exp_ne_zero _) hAs.ne', Real.log_exp]
    dsimp [f] at hmono
    linarith
  refine hmain.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hAs.le)
  exact mul_le_mul_of_nonneg_left (show s - r ≤ r₀ by linarith) (by positivity)

/-- **Cross-radius item (c-above).** The limit normalized mass is comparable across
small radii. -/
theorem crossRadiusABove {Λ : Lattice} {M : NeutralMotif Λ} (G : GroundSequence M)
    {n : Cell → ℝ} {c : Phys} {ρ K : ℝ} {m : ℕ} {η : ℝ → ℝ} :
    crossRadiusABove_statement G n c ρ K m η := by
  intro hP hdeg
  obtain ⟨C, hC, r₁, hr₁, hDev⟩ := freqAsm_deriv_lower frequencyDerivativeLowerInput_holds
    M hP.countMoment hP.uniformH2 hP.uniformTagKinetic c ρ hP.separation_pos hP.separated G
      hP.anchored
  let δ := min r₁ 1
  have hδ : 0 < δ := lt_min hr₁ one_pos
  have hδr₁ : δ ≤ r₁ := min_le_left _ _
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hcont : Continuous n := freqAnchor_limit_continuous hP.density_limit
  have hpos : ∀ t, 0 < t → 0 < densityGaussMass Λ n c t := by
    intro t ht
    have hA := crossRadiusLimitA_pos hP.countMoment hP.uniformH2 hP.uniformTagKinetic c ρ
      hP.separation_pos hP.separated G hP.anchored hP.density_limit m t ht
    exact (div_pos_iff_of_pos_right (pow_pos ht _)).mp hA
  have hmono : ∀ r s : ℝ, 0 < r → r ≤ s → s ≤ δ →
      frequency (densityGaussMass Λ n c) r + 3 * C * r ≤
        frequency (densityGaussMass Λ n c) s + 3 * C * s := by
    intro r s hr hrs hs
    apply le_of_tendsto_of_tendsto
      ((freqLimit_tendsto_freq G c hcont hP.density_limit hr (hpos r hr)).add_const _)
      ((freqLimit_tendsto_freq G c hcont hP.density_limit (hr.trans_le hrs)
        (hpos s (hr.trans_le hrs))).add_const _)
    filter_upwards [hDev] with j hj
    exact freqLimit_freq_mono G c j hC hδr₁ hδ1 hj hr hrs hs
  have hN : ∀ t, 0 < t → t ≤ δ → (m : ℝ) - 3 * C * t ≤
      frequency (densityGaussMass Λ n c) t := by
    intro t ht htδ
    exact crossRadius_frequency_lower_of_mono hdeg hmono ht htδ
  refine ⟨Real.exp (6 * C * δ), (Real.exp_pos _).le, δ, hδ, ?_⟩
  intro r s hr hrs hs
  exact crossRadius_upper_comparison_of_frequency hC
    (fun t ht => (freqLimit_hasDerivAt_densityGaussMass hcont c ht).differentiableAt)
    hpos hN hr hrs hs

end ThermalCrystals.Ground
