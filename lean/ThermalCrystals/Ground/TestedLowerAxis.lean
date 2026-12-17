import ThermalCrystals.Ground.PartialWaveLift
import Mathlib.Topology.MetricSpace.Equicontinuity

/-! The lower form row only enters through its tested value at X = 0.
Use the same equicontinuity as in scalar extraction. No pointwise bound
on the whole form vector or convergence away from the axis is needed. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace ThermalCrystals.Ground.SelectionGate

variable {X : Type*} [NormedAddCommGroup X] {L : ℝ}

/-- A persistent scalar value forces positive mass in a fixed ball. -/
theorem tested_axis {u : ℕ → X × Phys → ℂ} (equi : EquicontinuousOn u (closedBall 0 L))
    (small : Tendsto (fun n => ∫⁻ y in ball (0 : Phys) L,
      ENNReal.ofReal (‖u n (0,y)‖^2)) atTop (𝓝 0)) :
    ∀ y : Phys, ‖y‖ < L → Tendsto (fun n => u n (0,y)) atTop (𝓝 0) := by
  intro y hy
  have hi : ((0,y) : X × Phys) ∈ ball 0 L := by
    rw [mem_ball_zero_iff, Prod.norm_def]
    simpa using hy
  have cont : EquicontinuousAt u (0,y) := by
    have h := equi _ (ball_subset_closedBall hi)
    rwa [EquicontinuousWithinAt, nhdsWithin_eq_nhds.mpr
      (Filter.mem_of_superset (isOpen_ball.mem_nhds hi) ball_subset_closedBall)] at h
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r, hr, close⟩ := Metric.equicontinuousAt_iff.mp cont (ε/2) (half_pos hε)
  let b := min r (L - ‖y‖)
  have hb : 0 < b := lt_min hr (sub_pos.mpr hy)
  have inside : ball y b ⊆ ball (0 : Phys) L := by
    intro z hz
    have h := (mem_ball.mp hz).trans_le (min_le_right _ _)
    rw [dist_eq_norm] at h
    exact mem_ball_zero_iff.mpr (by linarith [norm_sub_norm_le z y])
  have price : 0 < ENNReal.ofReal ((ε/2)^2) * volume (ball y b) :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' (measure_ball_pos volume y hb).ne'
  filter_upwards [small.eventually (gt_mem_nhds price)] with n hn
  rw [dist_zero_right]
  by_contra! h
  apply not_le_of_gt hn
  rw [← setLIntegral_const]
  refine le_trans ?_ (lintegral_mono_set inside)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
  have hz' : dist ((0,z) : X × Phys) (0,y) < r := by
    simpa [Prod.dist_eq] using (mem_ball.mp hz).trans_le (min_le_left _ _)
  have osc := close (0,z) hz' n
  rw [dist_eq_norm] at osc
  have lo : ε/2 ≤ ‖u n (0,z)‖ := by
    linarith [norm_sub_norm_le (u n (0,y)) (u n (0,z))]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) lo 2)

end ThermalCrystals.Ground.SelectionGate
