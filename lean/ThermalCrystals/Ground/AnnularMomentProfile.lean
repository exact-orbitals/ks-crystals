module

public import ThermalCrystals.Ground.AnnularMomentDefs

/-!
# A radial function for the annular moments

A smooth bump function on `[1/4, 3/4]`, whose integral `∫ t^(m+2) η(t) dt` is positive for every
`m`.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace ThermalCrystals.Ground

/-- The smooth bump function about `1/2` that is one within distance `1/8` and zero beyond `1/4`.
-/
def annularProfile : ℝ → ℝ :=
  (⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩ : ContDiffBump (1 / 2 : ℝ))

theorem annularProfile_contDiff : ContDiff ℝ ∞ annularProfile :=
  ContDiffBump.contDiff _

theorem annularProfile_nonneg (t : ℝ) : 0 ≤ annularProfile t :=
  ContDiffBump.nonneg _

theorem annularProfile_tsupport : tsupport annularProfile ⊆ Icc (1 / 4) (3 / 4) := by
  unfold annularProfile
  rw [ContDiffBump.tsupport_eq]
  intro x hx
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
  constructor <;> linarith [hx.1, hx.2]

theorem annularProfile_half : annularProfile (1 / 2) = 1 :=
  ContDiffBump.one_of_mem_closedBall _ (Metric.mem_closedBall_self (by norm_num))

private theorem annularProfile_hasCompactSupport : HasCompactSupport annularProfile :=
  .intro (isCompact_Icc (a := (1 / 4 : ℝ)) (b := 3 / 4)) fun _ hx =>
    image_eq_zero_of_notMem_tsupport fun hmem => hx (annularProfile_tsupport hmem)

/-- The integral `∫ t^(m+2) η(t) dt` is positive. -/
theorem radialNormalization_annularProfile_pos (m : ℕ) : 0 < radialNormalization m annularProfile := by
  have hcont : Continuous (fun t : ℝ => t ^ (m + 2) * annularProfile t) :=
    (continuous_id.pow _).mul annularProfile_contDiff.continuous
  have hint : IntegrableOn (fun t : ℝ => t ^ (m + 2) * annularProfile t) (Ioi 0) :=
    (hcont.integrable_of_hasCompactSupport annularProfile_hasCompactSupport.mul_left).integrableOn
  have hset : Function.support (fun t : ℝ => t ^ (m + 2) * annularProfile t) ∩ Ioi (0 : ℝ) =
      Function.support annularProfile ∩ Ioi 0 := by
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
      fun t : ℝ => t ^ (m + 2) * annularProfile t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (pow_pos hx _).le (annularProfile_nonneg x)
  rw [radialNormalization, setIntegral_pos_iff_support_of_nonneg_ae hnonneg hint, hset]
  have h1 : (1 / 2 : ℝ) ∈ Function.support annularProfile := by
    rw [Function.mem_support, annularProfile_half]; norm_num
  exact (annularProfile_contDiff.continuous.isOpen_support.inter isOpen_Ioi).measure_pos
    volume ⟨1 / 2, h1, by norm_num⟩

end ThermalCrystals.Ground
