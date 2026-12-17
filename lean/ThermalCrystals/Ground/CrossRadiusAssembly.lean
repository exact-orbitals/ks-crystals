import ThermalCrystals.Ground.CrossRadiusLimit

/-! # Instantiating the positive-limit argument for a ground sequence -/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal InnerProductSpace ContDiff Laplacian

namespace ThermalCrystals.Ground

open PhysicalBoundary PhysicalSpectator SlotHarmonic

variable {Λ : Lattice}

/-- The Gaussian radial normalization is strictly positive. -/
theorem crossRadiusGamma_pos (m : ℕ) : 0 < crossRadiusGamma m := by
  have hs : (-1 : ℝ) < ((2 * m + 2 : ℕ) : ℝ) :=
    (by norm_num : (-1 : ℝ) < 0).trans_le (Nat.cast_nonneg _)
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-t ^ 2 / 2) * t ^ (2 * m + 2)) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ))
      (s := ((2 * m + 2 : ℕ) : ℝ)) (by norm_num) hs
    refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
    change t ^ (((2 * m + 2 : ℕ) : ℝ)) * Real.exp (-(1 / 2 : ℝ) * t ^ 2) = _
    rw [Real.rpow_natCast, show -(1 / 2 : ℝ) * t ^ 2 = -t ^ 2 / 2 by ring, mul_comm]
  have hset : Function.support (fun t : ℝ => Real.exp (-t ^ 2 / 2) * t ^ (2 * m + 2)) ∩
      Ioi (0 : ℝ) = Ioi 0 := by
    ext t
    constructor
    · exact fun ht => ht.2
    · intro ht
      refine ⟨Function.mem_support.2 ?_, ht⟩
      exact (mul_pos (Real.exp_pos _) (pow_pos ht _)).ne'
  have hnonneg (t : ℝ) : 0 ≤ Real.exp (-t ^ 2 / 2) * t ^ (2 * m + 2) := by
    apply mul_nonneg (Real.exp_pos _).le
    rw [show 2 * m + 2 = (m + 1) * 2 by omega, pow_mul]
    exact sq_nonneg _
  rw [crossRadiusGamma, setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall hnonneg) hint, hset]
  simp

/-- Positivity of `h_m` follows from the shared premise bundle. -/
theorem crossRadiusTangentConstant_pos_of_premises {M : NeutralMotif Λ} {G : GroundSequence M}
    {n : Cell → ℝ} {c : Phys} {ρ K : ℝ} {m : ℕ} {η : ℝ → ℝ}
    (hP : CrossRadiusPremises G n c ρ K m η) : 0 < crossRadiusTangentConstant m η := by
  obtain ⟨r₁, r₂, hprofile⟩ := hP.profile
  exact div_pos (sq_pos_of_ne_zero hprofile.normalization_ne) (crossRadiusGamma_pos m)

/-- The normalized mass of the uniform limit is strictly positive at every
positive radius. Near zero this is the polynomial lower bound in (F1); at
larger radii it follows by monotonicity. -/
theorem crossRadiusLimitA_pos {M : NeutralMotif Λ}
    (hmom : GroundCountExpMoment M) (hH : GroundUniformH2 M)
    (hT : GroundUniformTagKinetic M) (c : Phys) (a : ℝ) (ha : 0 < a)
    (hsep : ChartSeparated M c a) (G : GroundSequence M) (hanc : G.Anchored c (a / 96))
    {n : Cell → ℝ} (hn : TendstoUniformly G.density n atTop) (m : ℕ) (r : ℝ) (hr : 0 < r) :
    0 < crossRadiusLimitA Λ n c m r := by
  obtain ⟨Nstar, hNstar, r₀, hr₀, μ, hμ, hev⟩ :=
    frequency_ceiling M hmom hH hT c a ha hsep G hanc
  have hcont : Continuous n := freqAnchor_limit_continuous hn
  have hn0 : ∀ x, 0 ≤ n x := freqAnchor_limit_nonneg hn
  have hmass (t : ℝ) (ht : 0 < t) : Tendsto (fun j => G.mass c j t) atTop
      (𝓝 (densityGaussMass Λ n c t)) := by
    refine (freqAnchor_tendsto_densityGaussMass hn c ht).congr' ?_
    exact Eventually.of_forall fun j => (G.mass_eq_density c j ht).symm
  have hsmall (t : ℝ) (ht : 0 < t) (htr : t ≤ r₀) :
      0 < densityGaussMass Λ n c t := by
    have hlow : ∀ᶠ j in atTop, μ * t ^ (3 + 2 * Nstar) ≤ G.mass c j t := by
      filter_upwards [hev] with j hj
      exact hj.2.2 t ht htr
    have hle : μ * t ^ (3 + 2 * Nstar) ≤ densityGaussMass Λ n c t :=
      ge_of_tendsto (hmass t ht) hlow
    exact (mul_pos hμ (Real.rpow_pos_of_pos ht _)).trans_le hle
  unfold crossRadiusLimitA
  apply div_pos _ (pow_pos hr _)
  by_cases hrr : r ≤ r₀
  · exact hsmall r hr hrr
  · have hr₀r : r₀ ≤ r := (lt_of_not_ge hrr).le
    exact (hsmall r₀ hr₀ le_rfl).trans_le
      (densityGaussMass_mono_radius hcont hn0 c hr₀ hr₀r)

/-- Restrict the limit upper comparison in (c) to an eventual radius interval. -/
theorem crossRadiusLimitA_above {M : NeutralMotif Λ} {G : GroundSequence M} {n : Cell → ℝ}
    {c : Phys} {ρ K : ℝ} {m : ℕ} {η : ℝ → ℝ}
    (hP : CrossRadiusPremises G n c ρ K m η)
    (hdeg : Tendsto (frequency (densityGaussMass Λ n c)) (𝓝[>] 0) (𝓝 (m : ℝ)))
    (h : crossRadiusABove_statement G n c ρ K m η) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ q in 𝓝[>] (0 : ℝ), ∀ r s : ℝ,
      0 < r → r < s → s ≤ q → crossRadiusLimitA Λ n c m r ≤ C * crossRadiusLimitA Λ n c m s := by
  obtain ⟨C, hC, r₀, hr₀, hcomp⟩ := h hP hdeg
  refine ⟨C, hC, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hr₀] with q hq
  intro r s hr hrs hsq
  exact hcomp r s hr hrs.le (hsq.trans hq.2.le)

private theorem crossRadius_limsup_sub_le {u v : ℕ → ℝ} {R : ℝ}
    (huAbove : IsBoundedUnder (· ≤ ·) atTop u)
    (huBelow : IsBoundedUnder (· ≥ ·) atTop u)
    (hAbsAbove : IsBoundedUnder (· ≤ ·) atTop (fun j => |v j - u j|))
    (hlim : limsup (fun j => |v j - u j|) atTop ≤ R) :
    limsup v atTop - limsup u atTop ≤ R := by
  obtain ⟨D, hD⟩ := hAbsAbove.eventually_le
  have hdiffAbove : IsBoundedUnder (· ≤ ·) atTop (fun j => v j - u j) :=
    isBoundedUnder_of_eventually_le (hD.mono fun j hj => (le_abs_self _).trans hj)
  have hdiffBelow : IsBoundedUnder (· ≥ ·) atTop (fun j => v j - u j) :=
    isBoundedUnder_of_eventually_ge (a := -D) (hD.mono fun j hj => by
      have hneg := neg_abs_le (v j - u j)
      linarith)
  have hdiffLim : limsup (fun j => v j - u j) atTop ≤ R := by
    have hmono : limsup (fun j => v j - u j) atTop ≤
        limsup (fun j => |v j - u j|) atTop :=
      limsup_le_limsup (Eventually.of_forall fun j => le_abs_self _)
        hdiffBelow.isCoboundedUnder_le hAbsAbove
    exact hmono.trans hlim
  have hadd := limsup_add_le (f := atTop) (u := fun j => v j - u j) (v := u)
    hdiffBelow hdiffAbove huBelow.isCoboundedUnder_le huAbove
  have heq : (fun j => v j - u j) + u = v := by
    funext j
    simp
  rw [heq] at hadd
  have hadd' : limsup v atTop ≤ limsup (fun j => v j - u j) atTop + limsup u atTop := hadd
  linarith

private theorem crossRadius_limsup_abs_sub_le {u v : ℕ → ℝ} {R : ℝ}
    (huAbove : IsBoundedUnder (· ≤ ·) atTop u)
    (huBelow : IsBoundedUnder (· ≥ ·) atTop u)
    (hvAbove : IsBoundedUnder (· ≤ ·) atTop v)
    (hvBelow : IsBoundedUnder (· ≥ ·) atTop v)
    (hAbsAbove : IsBoundedUnder (· ≤ ·) atTop (fun j => |v j - u j|))
    (hlim : limsup (fun j => |v j - u j|) atTop ≤ R) :
    |limsup v atTop - limsup u atTop| ≤ R := by
  have hforward := crossRadius_limsup_sub_le huAbove huBelow hAbsAbove hlim
  have hreverseAbs : IsBoundedUnder (· ≤ ·) atTop (fun j => |u j - v j|) := by
    obtain ⟨D, hD⟩ := hAbsAbove.eventually_le
    exact isBoundedUnder_of_eventually_le (hD.mono fun j hj => by
      change |u j - v j| ≤ D
      rw [abs_sub_comm]
      exact hj)
  have hreverseLim : limsup (fun j => |u j - v j|) atTop ≤ R := by
    have heq : (fun j => |u j - v j|) = (fun j => |v j - u j|) := by
      funext j
      exact abs_sub_comm _ _
    rw [heq]
    exact hlim
  have hreverse := crossRadius_limsup_sub_le hvAbove hvBelow hreverseAbs hreverseLim
  rw [abs_le]
  constructor <;> linarith

/-- **Positive limit of `A` from (T-ii) and the integrated Gram
bound.** No fixed-radius convergence of the Gram sequence is assumed. -/
theorem crossRadius_A_limit_of_statements {M : NeutralMotif Λ} {G : GroundSequence M}
    {n : Cell → ℝ} {c : Phys} {ρ K : ℝ} {m : ℕ} {η : ℝ → ℝ}
    (habove : crossRadiusABove_statement G n c ρ K m η)
    (hint : crossRadiusIntegrated_statement G n c ρ K m η) :
    crossRadiusALimit_statement G n c ρ K m η := by
  intro hP hTangentTrace
  have hm : 0 < crossRadiusTangentConstant m η := crossRadiusTangentConstant_pos_of_premises hP
  obtain ⟨C, hC, B, hB, ε, r₀, hr₀, hε, hε0, hAupper, henergy, hUcross, hHcross⟩ :=
    hint hP hTangentTrace.frequency_degree
  obtain ⟨C₀, hC₀, hAabove⟩ := crossRadiusLimitA_above hP hTangentTrace.frequency_degree habove
  have hApos : ∀ r, 0 < r → 0 < crossRadiusLimitA Λ n c m r :=
    crossRadiusLimitA_pos hP.countMoment hP.uniformH2 hP.uniformTagKinetic c ρ
      hP.separation_pos hP.separated G hP.anchored hP.density_limit m
  have hAabove' : ∀ᶠ q in 𝓝[>] (0 : ℝ), ∀ r s : ℝ,
      0 < r → r < s → s ≤ q →
        crossRadiusLimitA Λ n c m r ≤ (C₀ + 1) * crossRadiusLimitA Λ n c m s := by
    filter_upwards [hAabove] with q hq r s hr hrs hsq
    have hs := hq r s hr hrs hsq
    have hpos := (hApos s (hr.trans hrs)).le
    nlinarith
  let Hplus : ℝ → ℝ := fun r => limsup (fun j => G.crossRadiusH c m η j r) atTop
  have hHcross' : ∀ r s : ℝ, 0 < r → r < s → s ≤ r₀ →
      |Hplus s - Hplus r| ≤ (B + 1) * crossRadiusLimitA Λ n c m s * |ε s| := by
    intro r s hr hrs hs₀
    have hb := hHcross r s hr hrs hs₀
    have habs : |Hplus s - Hplus r| ≤ B * crossRadiusLimitA Λ n c m s * ε s :=
      crossRadius_limsup_abs_sub_le
        (hTangentTrace.fixedRadius_bounded r hr).1 (hTangentTrace.fixedRadius_bounded r hr).2
        (hTangentTrace.fixedRadius_bounded s (hr.trans hrs)).1
        (hTangentTrace.fixedRadius_bounded s (hr.trans hrs)).2 hb.1 hb.2
    rw [abs_of_nonneg (hε0 s)]
    have hpos : 0 ≤ crossRadiusLimitA Λ n c m s * ε s :=
      mul_nonneg (hApos s (hr.trans hrs)).le (hε0 s)
    nlinarith
  have hqmem : ∀ᶠ q : ℝ in 𝓝[>] 0, q ∈ Ioo (0 : ℝ) r₀ := Ioo_mem_nhdsGT hr₀
  obtain ⟨H₀, hH₀, hHlim, hAlim⟩ := crossRadius_positive_limit_of_relative_error
    (crossRadiusLimitA Λ n c m) Hplus (fun r => |ε r|) (max (C₀ + 1) (B + 1))
    (crossRadiusTangentConstant m η)
    (lt_max_of_lt_right (by positivity)) hm hApos hTangentTrace.limsup_ratio (by simpa using hε.abs)
    (hAabove'.mono fun q hq r s hr hrs hsq =>
      (hq r s hr hrs hsq).trans (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (hApos s (hr.trans hrs)).le))
    (hqmem.mono fun q hq r s hr hrs hsq =>
      (hHcross' r s hr hrs (hsq.trans hq.2.le)).trans (by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_max_right _ _) (hApos s (hr.trans hrs)).le) (abs_nonneg _)))
  have hA₀ : 0 < H₀ / crossRadiusTangentConstant m η := div_pos hH₀ hm
  refine ⟨H₀ / crossRadiusTangentConstant m η, hA₀,
    (H₀ / crossRadiusTangentConstant m η) / 2, 2 * (H₀ / crossRadiusTangentConstant m η),
    half_pos hA₀, by linarith, ?_, hAlim⟩
  have hlo := hAlim.eventually (eventually_gt_nhds (half_lt_self hA₀))
  have hhi := hAlim.eventually (eventually_lt_nhds
    (show H₀ / crossRadiusTangentConstant m η < 2 * (H₀ / crossRadiusTangentConstant m η) by linarith))
  exact (hlo.and hhi).mono fun r hr => ⟨hr.1.le, hr.2.le⟩

end ThermalCrystals.Ground
