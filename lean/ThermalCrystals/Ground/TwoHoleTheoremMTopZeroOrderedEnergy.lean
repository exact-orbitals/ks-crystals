import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroPunctures

/-! # The bottom physical energy law on the full ordered X test -/

noncomputable section

open MeasureTheory Set Metric Filter
open scoped ContDiff InnerProductSpace ENNReal

namespace ThermalCrystals.Ground
open AxisBootstrap LiftRegularity

namespace TopZero

variable {d : ℕ}

theorem pair_congr_on {a : PartialWaveSpace d → ℝ} {b : Phys → ℝ}
    {O : Set (Chart d)} (inside : tsupport a ×ˢ tsupport b ⊆ O)
    {f g : Chart d → ℂ} (eq : EqOn f g O) : pair a b f = pair a b g := by
  unfold pair
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ O
  · rw [eq hz]
  · have hn : z ∉ tsupport (twoHoleTheoremMTensor a b) :=
      fun h => hz (inside (twoHoleTheoremMTensor_tsupport a b h))
    have e : a z.1 * b z.2 = 0 := by
      simpa only [twoHoleTheoremMTensor] using image_eq_zero_of_notMem_tsupport hn
    rw [e, zero_smul, zero_smul]

/-- Only the chart restriction of the regular form is needed in the
density argument. Continuity on the compact receiver ball suffices. -/
theorem form_mem_on_chart {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    {O : Set (Chart d)} (hO : MeasurableSet O) {s : ℝ}
    (hy : ∀ z ∈ O, z.2 ∈ closedBall (0 : Phys) s)
    (b : Phys → Q →L[ℂ] ℂ) (hb : Continuous b)
    (V : Chart d → Q) (hV : MemLp V 2 volume) :
    ∃ q : Chart d → ℂ, MemLp q 2 volume ∧ EqOn q (fun z => b z.2 (V z)) O := by
  let W := O.indicator (fun z : Chart d => b z.2)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Phys) s).exists_bound_of_continuousOn hb.continuousOn
  have hm : MemLp W ∞ volume := by
    refine memLp_top_of_bound ((aestronglyMeasurable_indicator_iff hO).mpr
      (hb.comp continuous_snd).aestronglyMeasurable) (max C 0) ?_
    filter_upwards with z
    by_cases hz : z ∈ O
    · simp only [W, indicator_of_mem hz]
      exact (hC _ (hy z hz)).trans (le_max_left _ _)
    · simp only [W, indicator_of_notMem hz, norm_zero]
      exact le_max_right _ _
  refine ⟨fun z => W z (V z),
    (ContinuousLinearMap.id ℂ (Q →L[ℂ] ℂ)).memLp_of_bilin 2 hm hV, ?_⟩
  intro z hz
  simp only [W, indicator_of_mem hz]

end TopZero

namespace GroundCell
open PhysicalBoundary Transport

attribute [local instance] InnerProductSpace.complexToReal

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n" => (M.q * l ^ 3 - 2)
local notation "K" => ColumnSpace' S n

end GroundCell
end ThermalCrystals.Ground
