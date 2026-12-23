module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Ball averages at a point of continuity

`twoHoleSecondTrace` reads the second trace as the limit, as the radius tends to zero, of ball
averages. Such averages converge when the averaged function agrees almost everywhere near the
centre with a function continuous there, and the limit is the value of that function.

* `tendsto_setAverage_ball_of_ae_eq`: if `f = g` almost everywhere on `ball x r` and `g` is
  continuous on `ball x r`, then `⨍_{ball x ρ} f → g x` as `ρ → 0⁺`.
* `limUnder_setAverage_ball_of_ae_eq`: under the same hypotheses the `limUnder` of the averages
  is `g x`.

The space is a proper metric space with a measure that is finite on compact sets and positive on
open sets: an additive Haar measure on a finite-dimensional normed space, such as the product
volume on `PartialWaveSpace d × Phys`, is one.
-/

@[expose] public noncomputable section
open MeasureTheory Metric Filter Topology Set

namespace ThermalCrystals.Ground

variable {α K : Type*} [MetricSpace α] [ProperSpace α] [MeasurableSpace α]
  [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]

omit [OpensMeasurableSpace α] in
/-- The average over a ball of a function close to a constant is close to that constant. -/
theorem norm_setAverage_ball_sub_le {g : α → K} {x : α} {ρ ε : ℝ} (hρ : 0 < ρ)
    (hint : IntegrableOn g (ball x ρ) μ) (hε : ∀ z ∈ ball x ρ, ‖g z - g x‖ ≤ ε) :
    ‖(⨍ z in ball x ρ, g z ∂μ) - g x‖ ≤ ε := by
  have hpos : μ (ball x ρ) ≠ 0 := (measure_ball_pos μ x hρ).ne'
  have hfin : μ (ball x ρ) ≠ ⊤ := measure_ball_lt_top.ne
  have hsub : (⨍ z in ball x ρ, g z ∂μ) - g x = ⨍ z in ball x ρ, (g z - g x) ∂μ := by
    rw [setAverage_fun_sub hint (integrableOn_const hfin eNorm_ne_top), setAverage_const hpos hfin]
  rw [hsub, setAverage_eq]
  have hreal : 0 < μ.real (ball x ρ) := ENNReal.toReal_pos hpos hfin
  have hI : ‖∫ z in ball x ρ, (g z - g x) ∂μ‖ ≤ ε * μ.real (ball x ρ) :=
    norm_setIntegral_le_of_norm_le_const (lt_top_iff_ne_top.2 hfin) hε
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hreal]
  calc (μ.real (ball x ρ))⁻¹ * ‖∫ z in ball x ρ, (g z - g x) ∂μ‖
      ≤ (μ.real (ball x ρ))⁻¹ * (ε * μ.real (ball x ρ)) := by gcongr
    _ = ε := by field_simp

/-- **Lebesgue points.** If `f = g` almost everywhere on `ball x r` and `g` is continuous on
`ball x r`, the averages of `f` over `ball x ρ` tend to `g x` as `ρ → 0⁺`. -/
theorem tendsto_setAverage_ball_of_ae_eq {f g : α → K} {x : α} {r : ℝ} (hr : 0 < r)
    (hfg : ∀ᵐ z ∂μ, z ∈ ball x r → f z = g z) (hg : ContinuousOn g (ball x r)) :
    Tendsto (fun ρ => ⨍ z in ball x ρ, f z ∂μ) (𝓝[>] 0) (𝓝 (g x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hgx : ContinuousAt g x := hg.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr))
  obtain ⟨η, hη, hgη⟩ := Metric.continuousAt_iff.1 hgx (ε / 2) (half_pos hε)
  have hmem : Ioo (0 : ℝ) (min η (r / 2)) ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT (lt_min hη (half_pos hr))
  filter_upwards [hmem] with ρ hρ
  have hρ0 : 0 < ρ := hρ.1
  have hρη : ρ < η := lt_of_lt_of_le hρ.2 (min_le_left _ _)
  have hρr : ρ < r / 2 := lt_of_lt_of_le hρ.2 (min_le_right _ _)
  have hcb : closedBall x ρ ⊆ ball x r := closedBall_subset_ball (by linarith)
  have hint : IntegrableOn g (ball x ρ) μ :=
    ((hg.mono hcb).integrableOn_compact (isCompact_closedBall x ρ)).mono_set ball_subset_closedBall
  have heq : (⨍ z in ball x ρ, f z ∂μ) = ⨍ z in ball x ρ, g z ∂μ := by
    refine setAverage_congr_fun measurableSet_ball ?_
    filter_upwards [hfg] with z hz hzρ
    exact hz (ball_subset_ball (by linarith) hzρ)
  have hbound : ∀ z ∈ ball x ρ, ‖g z - g x‖ ≤ ε / 2 := fun z hz =>
    (le_of_lt (by simpa [dist_eq_norm] using hgη (lt_trans (mem_ball.1 hz) hρη)))
  rw [dist_eq_norm, heq]
  exact lt_of_le_of_lt (norm_setAverage_ball_sub_le hρ0 hint hbound) (half_lt_self hε)

/-- Under the hypotheses of `tendsto_setAverage_ball_of_ae_eq`, the `limUnder` of the ball
averages is the value of the continuous version at the centre. -/
theorem limUnder_setAverage_ball_of_ae_eq {f g : α → K} {x : α} {r : ℝ} (hr : 0 < r)
    (hfg : ∀ᵐ z ∂μ, z ∈ ball x r → f z = g z) (hg : ContinuousOn g (ball x r)) :
    limUnder (𝓝[>] (0 : ℝ)) (fun ρ => ⨍ z in ball x ρ, f z ∂μ) = g x :=
  (tendsto_setAverage_ball_of_ae_eq hr hfg hg).limUnder_eq

end ThermalCrystals.Ground
