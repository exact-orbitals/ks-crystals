import ThermalCrystals.Ground.CrossRadiusStatements

/-!
# A cross-radius profile exists

`CrossRadiusPremises.profile` asks for `∃ r₁ r₂, CrossRadiusProfile m η r₁ r₂` for the profile
`η` that the premises carry. `exists_crossRadiusProfile` supplies one profile (a smooth bump on
`[1/4, 3/4]`), valid at every degree.
-/

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace ThermalCrystals.Ground

/-- The cross-radius profile: the smooth bump about `1/2` with inner radius `1/8` and
outer radius `1/4`. -/
def cfinalProfile : ℝ → ℝ :=
  (⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩ : ContDiffBump (1 / 2 : ℝ))

theorem cfinalProfile_contDiff : ContDiff ℝ ∞ cfinalProfile :=
  ContDiffBump.contDiff _

theorem cfinalProfile_nonneg (t : ℝ) : 0 ≤ cfinalProfile t :=
  ContDiffBump.nonneg _

theorem cfinalProfile_tsupport : tsupport cfinalProfile ⊆ Icc (1 / 4) (3 / 4) := by
  unfold cfinalProfile
  rw [ContDiffBump.tsupport_eq]
  intro x hx
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
  constructor <;> linarith [hx.1, hx.2]

theorem cfinalProfile_half : cfinalProfile (1 / 2) = 1 :=
  ContDiffBump.one_of_mem_closedBall _ (Metric.mem_closedBall_self (by norm_num))

/-- **A cross-radius profile exists**, at every degree. -/
theorem exists_crossRadiusProfile (m : ℕ) :
    CrossRadiusProfile m cfinalProfile (1 / 4) (3 / 4) := by
  have hsupp := cfinalProfile_tsupport
  have hc : HasCompactSupport cfinalProfile := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (1 / 4 : ℝ)) (b := 3 / 4))
      fun x hx => ?_
    exact image_eq_zero_of_notMem_tsupport fun hmem => hx (hsupp hmem)
  have hpos : 0 < crossRadiusI m cfinalProfile := by
    have hcont : Continuous (fun t : ℝ => t ^ (m + 2) * cfinalProfile t) :=
      (continuous_id.pow _).mul cfinalProfile_contDiff.continuous
    have hint : IntegrableOn (fun t : ℝ => t ^ (m + 2) * cfinalProfile t) (Ioi 0) :=
      (hcont.integrable_of_hasCompactSupport hc.mul_left).integrableOn
    have hset : Function.support (fun t : ℝ => t ^ (m + 2) * cfinalProfile t) ∩ Ioi (0 : ℝ) =
        Function.support cfinalProfile ∩ Ioi 0 := by
      ext x
      simp only [Set.mem_inter_iff, Function.mem_support, Set.mem_Ioi]
      by_cases hx : 0 < x
      · constructor
        · rintro ⟨hf, hx'⟩
          exact ⟨fun hη => hf (by simp [hη]), hx'⟩
        · rintro ⟨hη, hx'⟩
          exact ⟨mul_ne_zero (pow_ne_zero _ hx.ne') hη, hx'⟩
      · simp [hx]
    have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun t : ℝ => t ^ (m + 2) * cfinalProfile t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact mul_nonneg (pow_pos hx _).le (cfinalProfile_nonneg x)
    rw [crossRadiusI, setIntegral_pos_iff_support_of_nonneg_ae hnonneg hint, hset]
    have h1 : (1 / 2 : ℝ) ∈ Function.support cfinalProfile := by
      rw [Function.mem_support, cfinalProfile_half]; norm_num
    exact (cfinalProfile_contDiff.continuous.isOpen_support.inter isOpen_Ioi).measure_pos
      volume ⟨1 / 2, h1, by norm_num⟩
  exact ⟨cfinalProfile_contDiff, hsupp, by norm_num, by norm_num, cfinalProfile_nonneg,
    hpos.ne'⟩

end ThermalCrystals.Ground
