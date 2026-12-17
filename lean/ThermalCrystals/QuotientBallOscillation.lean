import ThermalCrystals.QuotientLevelStrip
import ThermalCrystals.QuotientBallRestriction
import ThermalCrystals.QuotientLevelEnergyScale
import ThermalCrystals.QuotientBallAlternative
import ThermalCrystals.QuotientLevelSmallness

/-! De Giorgi oscillation decay on the physical three-dimensional ball. -/
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal
namespace ThermalCrystals.Interior

/-- One side of De Giorgi's alternative, with a gain fixed before every solution
and radius. Every strip and energy estimate comes from the actual weak derivatives. -/
theorem upper_improvement_of_level_energy {ell Λ : ℝ} (he : 0 < ell) (hΛ : 0 ≤ Λ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧
    ∀ {c : Phys} {r K : ℝ} {U : Phys → ℝ} {D : Fin 3 → Phys → ℝ},
    0 < r → 0 ≤ K → (∀ i, HasWeakPartialOn U (D i) (ball c (2*r)) i) →
    BallLevelEnergy c (2*r) U D ell Λ K → UpperBallImprovement U c r δ (K/ell) := by
  obtain ⟨ν,hν,hsmall⟩ := small_superlevel_upper he hΛ
  obtain ⟨N,hN,H⟩ := shrink_half_levels (shrinkingEnergyConst_nonneg he hΛ) hν
  let δ := levelDistance 1 (N+1)
  have hδ : 0 < δ := levelDistance_pos (by norm_num) _
  refine ⟨δ,hδ,?_,?_⟩
  · simpa only [δ,levelDistance,pow_zero,div_one] using
      (levelDistance_antitone (w := 1) (by norm_num) (Nat.zero_le (N+1)))
  intro c r K U D hr hK h hEn M w hw hM hhalf hsource
  let E := fun k => ∫ x in ball c r ∩ {x | k<U x}, ‖derivativeField D x‖^2
  have hr2 : r < 2*r := by linarith
  have hsub := ball_subset_ball (x := c) hr2.le
  have h' i := weak_partial_restrict (h i) hsub
  have hs : δ*w = levelDistance w (N+1) := by dsimp [δ,levelDistance]; ring
  have hl : (volume.restrict (ball c r)).real {x | M-levelDistance w N<U x} ≤ ν*r^3 := by
    apply H c hr hw U E (h' 0).1.aestronglyMeasurable
    · simpa only [measureReal_restrict_apply' measurableSet_ball,inter_comm] using hhalf
    · rwa [← hs]
    · intro k l hkl
      simpa only [measureReal_restrict_apply' measurableSet_ball,inter_comm] using
        ball_level_strip hr.le hr2 hkl h
    · intro k hk hsrc
      exact ⟨integral_nonneg fun _ => sq_nonneg _,energy_for_shrinking hr he hΛ hK hk h hEn hM hsrc⟩
  have hforce : K*r^2 ≤ ell*(δ*w) := by
    have hh := mul_le_mul_of_nonneg_left hsource he.le
    field_simp [he.ne'] at hh
    linarith only [hh]
  have hdist : levelDistance w N = 2*(δ*w) := (levelDistance_succ w N).trans (by rw [hs])
  have hbound : ∀ᵐ x ∂volume.restrict (ball c r), U x ≤ M-levelDistance w N+2*(δ*w) := by
    rw [hdist,sub_add_cancel]
    exact ae_mono (Measure.restrict_mono_set _ hsub) hM
  have hmeas : volume.real (superlevel c r U (M-levelDistance w N)) ≤ ν*r^3 := by
    simpa only [superlevel,measureReal_restrict_apply' measurableSet_ball,inter_comm] using hl
  have hh := hsmall c U D hr (mul_pos hδ hw) hK hforce h' (ballLevelEnergy_restrict hEn hsub) hbound hmeas
  refine hh.mono fun x hx => hx.trans_eq ?_
  linarith only [hdist]

/-- Uniform scalar oscillation decay including the explicit forcing scale.
Both signs have the original quotient equation's level energy. -/
theorem oscillation_of_signed_levels {ell Λ : ℝ} (he : 0 < ell) (hΛ : 0 ≤ Λ) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ {U : Phys → ℝ} {R K : ℝ},
    0 < R → 0 ≤ K →
    (∀ c, ∃ D : Fin 3 → Phys → ℝ, (∀ i, HasWeakPartialOn U (D i) (ball c R) i) ∧
      BallLevelEnergy c R U D ell Λ K) →
    (∀ c, ∃ D : Fin 3 → Phys → ℝ, (∀ i, HasWeakPartialOn (-U) (D i) (ball c R) i) ∧
      BallLevelEnergy c R (-U) D ell Λ K) →
    BallOscillationReduction U R (1/4) q ((K/ell)*(R/2)^2) := by
  obtain ⟨δ,hδ,hδhalf,H⟩ := upper_improvement_of_level_energy he hΛ
  refine ⟨1-δ,by linarith,by linarith,?_⟩
  intro U R K hR hK hp hm c r hr hrR l w hw hin
  obtain ⟨D,hd,hE⟩ := hp c
  obtain ⟨D',hd',hE'⟩ := hm c
  have hhalf : 0 < r/2 := by positivity
  have hsub := ball_subset_ball (x := c) hrR
  have htwo : 2*(r/2)=r := by ring
  have hpos := H (c := c) (U := U) hhalf hK (D := D) (by simpa only [htwo] using fun i => weak_partial_restrict (hd i) hsub)
    (by simpa only [htwo] using ballLevelEnergy_restrict hE hsub)
  have hneg := H (c := c) (U := -U) hhalf hK (D := D') (by simpa only [htwo] using fun i => weak_partial_restrict (hd' i) hsub)
    (by simpa only [htwo] using ballLevelEnergy_restrict hE' hsub)
  have hU := (weak_partial_restrict (hd 0) (ball_subset_ball (x := c) (show r/2 ≤ R by linarith))).1.aestronglyMeasurable
  obtain ⟨l',H'⟩ := interval_reduction_of_halves hhalf (div_nonneg hK he.le) hw hU
    (by simpa only [htwo] using hin) hpos hneg
  refine ⟨l',?_⟩
  convert H' using 1
  all_goals field_simp [hR.ne']
  ring

end ThermalCrystals.Interior
