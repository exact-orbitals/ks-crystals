module

public import ThermalCrystals.Ground.AxisRescalingMollifier

/-! Reproduction and product-chart derivative bounds for the zero-source blow-up limit. -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped ContDiff Topology
namespace ThermalCrystals.Ground.AxisBootstrap

/-- A continuous weak solution with zero source is exactly its radial average
at every scale whose testing ball stays inside the chart. -/
theorem WeakPoissonOn.eq_radialAverage_zero {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Ω : Set (Chart d)} {u : Chart d → E} (hpde : WeakPoissonOn Ω u 0)
    (hu : IntegrableOn u Ω) {w : Chart d} (hc : ContinuousAt u w)
    {t : ℝ} (ht : 0 < t) (hball : ball w (2*t) ⊆ Ω) :
    average Ω (kernel d) t⁻¹ u w = u w := by
  have h := hpde.rescaled_average_error hu (integrable_zero _ _ _) hc ht
    (ε := 0) le_rfl hball (.of_forall fun z => by simp)
  simp only [zero_mul] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))

private theorem WeakPoissonOn.eventually_eq_average_zero {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Ω : Set (Chart d)} {u : Chart d → E} (hpde : WeakPoissonOn Ω u 0)
    (hΩ : IsOpen Ω) (hu : IntegrableOn u Ω) (hc : ContinuousOn u Ω)
    {w : Chart d} {t : ℝ} (ht : 0 < t) (hball : ball w (3*t) ⊆ Ω) :
    u =ᶠ[𝓝 w] average Ω (kernel d) t⁻¹ u := by
  filter_upwards [ball_mem_nhds w ht] with x hx
  have hxΩ : x ∈ Ω := hball (ball_subset_ball (by linarith) hx)
  have hstep : ball x (2*t) ⊆ ball w (3*t) :=
    ball_subset_ball' (by linarith [mem_ball.mp hx])
  exact (hpde.eq_radialAverage_zero hu ((hc x hxΩ).continuousAt (hΩ.mem_nhds hxΩ))
    ht (hstep.trans hball)).symm

/-- Smoothness of the harmonic limit follows from reproduction, including on
the two coordinate axes. -/
theorem WeakPoissonOn.contDiffOn_zero_source {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Ω : Set (Chart d)} {u : Chart d → E} (hpde : WeakPoissonOn Ω u 0)
    (hΩ : IsOpen Ω) (hu : IntegrableOn u Ω) (hc : ContinuousOn u Ω) :
    ContDiffOn ℝ ∞ u Ω := by
  intro w hw
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hw)
  let t := r/4
  have ht : 0 < t := by dsimp [t]; positivity
  have hb : ball w (3*t) ⊆ Ω := (ball_subset_ball (by dsimp [t]; linarith)).trans hsub
  have sm := average_smooth (kernel_smooth d) (kernel_compact d) hu
    (inv_nonneg.mpr ht.le)
  exact (sm.contDiffAt.congr_of_eventuallyEq
    (hpde.eventually_eq_average_zero hΩ hu hc ht hb)).contDiffWithinAt

/-- The product-chart derivative estimate behind the global polynomial-growth
argument. The inverse scale occurs to order dimension plus derivative order. -/
theorem WeakPoissonOn.zero_source_iteratedFDeriv_bound {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Ω : Set (Chart d)} {u : Chart d → E} (hpde : WeakPoissonOn Ω u 0)
    (hΩ : IsOpen Ω) (hu : IntegrableOn u Ω) (hc : ContinuousOn u Ω)
    {w : Chart d} {t : ℝ} (ht : 0 < t) (hball : ball w (3*t) ⊆ Ω) (k : ℕ) :
    ‖iteratedFDeriv ℝ k u w‖ ≤
      (t⁻¹)^(dimension d+k)*jetBound (kernel d) k*∫ z in ball w (2*t), ‖u z‖ := by
  have hb : ball w (2*t) ⊆ Ω := (ball_subset_ball (by linarith)).trans hball
  have he := hpde.eventually_eq_average_zero hΩ hu hc ht hball
  rw [(he.iteratedFDeriv ℝ k).eq_of_nhds]
  have h := average_jet_bound (kernel_smooth d) (kernel_compact d)
    (fun _ => kernel_zero) hu (inv_pos.mpr ht) k w
  simpa only [inv_inv, Measure.restrict_restrict_of_subset hb] using h

end ThermalCrystals.Ground.AxisBootstrap
