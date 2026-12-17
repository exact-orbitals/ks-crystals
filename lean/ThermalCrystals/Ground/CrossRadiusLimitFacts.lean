import ThermalCrystals.Ground.CrossRadiusAssembly
import ThermalCrystals.Ground.FrequencyBounds

/-!
# Limit facts for cross-radius item (b): a modulus for `N → m`, `N_j → N`, uniform `A_j → A`
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology

namespace ThermalCrystals.Ground

open private freqLimit_tendsto_freq from ThermalCrystals.Ground.FrequencyLimit

variable {Λ : Lattice}

/-- A modulus of convergence for a limit at `0⁺`: `|f t - m| ≤ θ s` for `t ≤ s ≤ r₀`. -/
theorem exists_modulus {f : ℝ → ℝ} {m : ℝ} (h : Tendsto f (𝓝[>] 0) (𝓝 m)) :
    ∃ r₀ > (0 : ℝ), ∃ θ : ℝ → ℝ, (∀ s, 0 ≤ θ s) ∧ Tendsto θ (𝓝[>] 0) (𝓝 0) ∧
      ∀ s, 0 < s → s ≤ r₀ → ∀ t, 0 < t → t ≤ s → |f t - m| ≤ θ s := by
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), |f t - m| < 1 := by
    have := (Metric.tendsto_nhds.1 h) 1 one_pos
    simpa [Real.dist_eq] using this
  obtain ⟨r₀, hr₀, hr₀'⟩ : ∃ r₀ > (0 : ℝ), ∀ t, 0 < t → t ≤ r₀ → |f t - m| < 1 := by
    rcases (mem_nhdsGT_iff_exists_Ioo_subset.1 hev) with ⟨u, hu, hsub⟩
    refine ⟨u / 2, by simpa using hu, fun t ht htu => hsub ⟨ht, ?_⟩⟩
    have : (0 : ℝ) < u := hu
    linarith
  set θ : ℝ → ℝ := fun s => sSup ((fun t => |f t - m|) '' Ioc 0 s) with hθ
  have hbdd : ∀ s, 0 < s → s ≤ r₀ → BddAbove ((fun t => |f t - m|) '' Ioc 0 s) := fun s hs hsr =>
    ⟨1, by rintro _ ⟨t, ht, rfl⟩; exact (hr₀' t ht.1 (ht.2.trans hsr)).le⟩
  have hθ0 : ∀ s, 0 ≤ θ s := fun s => by
    simp only [hθ]
    rcases (Ioc 0 s).eq_empty_or_nonempty with he | hne
    · simp [he]
    · obtain ⟨t, ht⟩ := hne
      by_cases hb : BddAbove ((fun t => |f t - m|) '' Ioc 0 s)
      · exact (abs_nonneg _).trans (le_csSup hb ⟨t, ht, rfl⟩)
      · simp [Real.sSup_def, hb]
  refine ⟨r₀, hr₀, θ, hθ0, ?_, fun s hs hsr t ht hts => ?_⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    have hε2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), dist (f t) m < ε / 2 := (Metric.tendsto_nhds.1 h) _ (half_pos hε)
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hε2
    filter_upwards [Ioo_mem_nhdsGT hu] with s hs
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hθ0 s)]
    have : θ s ≤ ε / 2 := by
      simp only [hθ]
      refine csSup_le ?_ ?_
      · exact ⟨_, ⟨s, ⟨hs.1, le_rfl⟩, rfl⟩⟩
      · rintro _ ⟨t, ht, rfl⟩
        have := hsub ⟨ht.1, lt_of_le_of_lt ht.2 hs.2⟩
        have h2 : dist (f t) m < ε / 2 := this
        rw [Real.dist_eq] at h2
        exact h2.le
    linarith
  · exact le_csSup (hbdd s hs hsr) ⟨t, ⟨ht, hts⟩, rfl⟩

theorem crossRadius_limit_mass_pos {M : NeutralMotif Λ} {G : GroundSequence M} {n : Cell → ℝ}
    {c : Phys} {ρ K : ℝ} {m : ℕ} {η : ℝ → ℝ} (hP : CrossRadiusPremises G n c ρ K m η) {t : ℝ}
    (ht : 0 < t) : 0 < densityGaussMass Λ n c t := by
  have hA := crossRadiusLimitA_pos hP.countMoment hP.uniformH2 hP.uniformTagKinetic c ρ
    hP.separation_pos hP.separated G hP.anchored hP.density_limit m t ht
  exact (div_pos_iff_of_pos_right (pow_pos ht _)).mp hA

theorem crossRadius_freq_tendsto {M : NeutralMotif Λ} {G : GroundSequence M} {n : Cell → ℝ}
    {c : Phys} {ρ K : ℝ} {m : ℕ} {η : ℝ → ℝ} (hP : CrossRadiusPremises G n c ρ K m η) {t : ℝ}
    (ht : 0 < t) :
    Tendsto (fun j => G.freq c j t) atTop (𝓝 (frequency (densityGaussMass Λ n c) t)) :=
  freqLimit_tendsto_freq G c (freqAnchor_limit_continuous hP.density_limit) hP.density_limit ht
    (crossRadius_limit_mass_pos hP ht)

/-- Uniform convergence of the normalized masses on `[r, s]`. -/
theorem crossRadiusA_uniform {M : NeutralMotif Λ} {G : GroundSequence M} {n : Cell → ℝ}
    {c : Phys} {ρ K : ℝ} {m : ℕ} {η : ℝ → ℝ} (hP : CrossRadiusPremises G n c ρ K m η)
    {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in atTop, ∀ t ∈ Icc r s,
      |G.crossRadiusA c m j t - crossRadiusLimitA Λ n c m t| < δ := by
  have hs : 0 < s := hr.trans_le hrs
  have hcont : Continuous n := freqAnchor_limit_continuous hP.density_limit
  set V : ℝ := ∫ x : Phys, gaussKernel s x with hV
  have hV0 : 0 ≤ V := integral_nonneg fun x => (gaussKernel_pos s x).le
  set ε' : ℝ := δ * r ^ (3 + 2 * m) / (V + 1) with hε'
  have hε'0 : 0 < ε' := by positivity
  filter_upwards [Metric.tendstoUniformly_iff.1 hP.density_limit ε' hε'0] with j hj t ht
  have ht0 : 0 < t := hr.trans_le ht.1
  have hint : ∀ v : Cell → ℝ, Continuous v →
      Integrable fun x : Phys => gaussKernel t x * v (greenProjection Λ (c + x)) := fun v hv =>
    (integrable_gaussKernel ht0).mul_bdd
      (hv.measurable.comp ((measurable_liftId Λ).comp (measurable_const_add c))).aestronglyMeasurable
      (ae_of_all _ fun x => ContinuousMap.norm_coe_le_norm (⟨v, hv⟩ : C(Cell, ℝ)) _)
  have hdens : ∀ x, |G.density j x - n x| < ε' := fun x => by
    have := hj x
    rw [Real.dist_eq] at this
    rw [abs_sub_comm]; exact this
  have hM : |G.mass c j t - densityGaussMass Λ n c t| ≤ ε' * V := by
    rw [G.mass_eq_density c j ht0]
    unfold densityGaussMass
    rw [← integral_sub (hint _ (G.isDensity j).1) (hint _ hcont), ← Real.norm_eq_abs]
    calc ‖∫ x, (gaussKernel t x * G.density j (greenProjection Λ (c + x)) -
          gaussKernel t x * n (greenProjection Λ (c + x)))‖
        ≤ ∫ x, ε' * gaussKernel s x := by
          refine norm_integral_le_of_norm_le ((integrable_gaussKernel hs).const_mul _)
            (ae_of_all _ fun x => ?_)
          rw [← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_pos (gaussKernel_pos t x), mul_comm]
          exact mul_le_mul (hdens _).le (gaussKernel_mono ht0 ht.2 x) (gaussKernel_pos t x).le
            hε'0.le
      _ = ε' * V := integral_const_mul _ _
  have hpow : 0 < t ^ (3 + 2 * m) := pow_pos ht0 _
  unfold GroundSequence.crossRadiusA crossRadiusLimitA
  rw [← sub_div, abs_div, abs_of_pos hpow, div_lt_iff₀ hpow]
  calc |G.mass c j t - densityGaussMass Λ n c t| ≤ ε' * V := hM
    _ < δ * r ^ (3 + 2 * m) := by
      rw [hε', div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      have : 0 < δ * r ^ (3 + 2 * m) := by positivity
      nlinarith
    _ ≤ δ * t ^ (3 + 2 * m) := by
      gcongr; exact ht.1

end ThermalCrystals.Ground
