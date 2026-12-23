module

public import ThermalCrystals.Ground.AxisBootstrapChartMass
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Topology.UniformSpace.Ascoli

/-! One subsequence of smooth radial averages on all compact subsets of the chart. -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped Topology
namespace ThermalCrystals.Ground.AxisBootstrap

/-- The compact-open Arzelà–Ascoli extraction, with tail hypotheses. The
finitely many early functions need only their existing continuity; none of
the chart estimates is imposed on those functions. -/
theorem axis_averages_compact_subsequence {d : ℕ} (v : ℕ → C(Chart d, ℂ))
    (pointwise_bound : ∀ x, ∃ M : ℝ, ∀ᶠ i in atTop, ‖v i x‖ ≤ M)
    (equicont_tail : ∀ x, ∀ ε > (0:ℝ), ∃ r > (0:ℝ), ∀ᶠ i in atTop,
      ∀ y ∈ ball x r, dist (v i x) (v i y) < ε) :
    ∃ H : C(Chart d, ℂ), ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ R : ℝ, TendstoUniformlyOn (fun i z => v (σ i) z) H atTop (closedBall 0 R) := by
  let S := Set.range v
  have hS : Equicontinuous (fun w : S => (w.1 : Chart d → ℂ)) := by
    intro x
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    obtain ⟨r, hr, htail⟩ := equicont_tail x ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp htail
    have hinit : ∀ᶠ y in 𝓝 x, ∀ i ∈ Finset.range N, dist (v i x) (v i y)<ε := by
      refine (eventually_all_finset _).mpr fun i _ => ?_
      have hcont : Continuous (fun y => dist (v i x) (v i y)) :=
        continuous_const.dist (v i).continuous
      have hzero : Tendsto (fun y => dist (v i x) (v i y)) (𝓝 x) (𝓝 0) := by
        have hT : Tendsto (fun y => dist (v i x) (v i y)) (𝓝 x)
            (𝓝 (dist (v i x) (v i x))) := hcont.continuousAt
        simpa only [dist_self] using hT
      exact hzero.eventually_lt_const hε
    filter_upwards [hinit, ball_mem_nhds x hr] with y hy hyr w
    obtain ⟨i, hi⟩ : ∃ i, v i = w.1 := w.2
    rw [← hi]
    by_cases hiN : N ≤ i
    · exact hN i hiN y hyr
    · exact hy i (Finset.mem_range.mpr (lt_of_not_ge hiN))
  have cover : ⋃₀ ({K : Set (Chart d) | IsCompact K}) = univ := by
    ext x
    simp only [mem_univ, iff_true]
    exact mem_sUnion_of_mem (mem_singleton x) isCompact_singleton
  have : T2Space (UniformOnFun (Chart d) ℂ {K | IsCompact K}) :=
    UniformOnFun.t2Space_of_covering cover
  have hEmb : IsClosedEmbedding
      (UniformOnFun.ofFun {K : Set (Chart d) | IsCompact K} ∘
        (fun v : C(Chart d, ℂ) => (v : Chart d → ℂ))) :=
    ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
  have hc : IsCompact (closure S) := by
    refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (𝔖 := {K : Set (Chart d) | IsCompact K})
      (F := fun v : C(Chart d, ℂ) => (v : Chart d → ℂ))
      (fun _ h => h) hEmb (fun K _ => hS.equicontinuousOn K) ?_
    intro K hK x hx
    obtain ⟨M, hM⟩ := pointwise_bound x
    obtain ⟨N, hN⟩ := eventually_atTop.mp hM
    let L := max M (∑ i ∈ Finset.range N, ‖v i x‖)
    refine ⟨closedBall (0:ℂ) L, isCompact_closedBall _ _, ?_⟩
    rintro _ ⟨i, rfl⟩
    rw [mem_closedBall_zero_iff]
    by_cases hi : N ≤ i
    · exact (hN i hi).trans (le_max_left _ _)
    · exact (Finset.single_le_sum (fun j _ => norm_nonneg (v j x))
        (Finset.mem_range.mpr (lt_of_not_ge hi))).trans (le_max_right _ _)
  obtain ⟨H, _, σ, hσ, hlim⟩ := hc.tendsto_subseq (fun i => subset_closure (mem_range_self i))
  refine ⟨H, σ, hσ, fun R => ?_⟩
  exact (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hlim)
    (closedBall 0 R) (isCompact_closedBall _ _)

end ThermalCrystals.Ground.AxisBootstrap
