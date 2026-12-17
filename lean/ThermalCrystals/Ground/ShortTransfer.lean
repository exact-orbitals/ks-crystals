import ThermalCrystals.Ground.OriginRowsLocal
import ThermalCrystals.Ground.TheoremJLimit

/-! Pointwise convergence of the dipole projection on a chart ball. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Set Filter
open scoped Topology Asymptotics
namespace ThermalCrystals.Ground.JOrigin
open AxisBootstrap

variable {d : ℕ} {L B : ℝ} {a : Chart d → ℂ} {f : ℕ → Chart d → ℂ}

/-- The common bound on the ball dominates each spherical coefficient. -/
theorem tendsto_chartPi1
    (ct : ∀ n, ContinuousOn (f n) (ball 0 L))
    (bd : ∀ n, ∀ z ∈ ball (0 : Chart d) L, ‖f n z‖ ≤ B)
    (lim : ∀ z ∈ ball (0 : Chart d) L, Tendsto (fun n => f n z) atTop (𝓝 (a z)))
    {z : Chart d} (hz : z ∈ ball (0 : Chart d) L) :
    Tendsto (fun n => chartPi1 (f n) z) atTop (𝓝 (chartPi1 a z)) := by
  dsimp only [chartPi1,partialWave]
  refine tendsto_finsetSum _ fun i _ => Tendsto.const_smul ?_ _
  obtain ⟨K,hK⟩ := exists_bound_Yk ⟨1,i⟩
  unfold angCoeff
  refine tendsto_integral_of_dominated_convergence (fun _ => K * B)
    (fun n => (integrable_Yk_smul ⟨1,i⟩
      (theoremJ_slice_integrable_of_continuousOn (ct n) hz)).aestronglyMeasurable)
    (integrable_const _) (fun n => ?_) ?_
  · filter_upwards with dir
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (hK dir) (bd n _ (theoremJ_sphere_point_mem_ball hz dir))
      (norm_nonneg _) ((abs_nonneg _).trans (hK dir))
  · filter_upwards with dir
    exact (lim _ (theoremJ_sphere_point_mem_ball hz dir)).const_smul _

/-- The limit fixes the neighborhood before the finite sequence is tested
at any chosen point and tolerance. -/
theorem transfer_cap (hL : 0 < L)
    (ct : ∀ n, ContinuousOn (f n) (ball 0 L))
    (bd : ∀ n, ∀ z ∈ ball (0 : Chart d) L, ‖f n z‖ ≤ B)
    (lim : ∀ z ∈ ball (0 : Chart d) L, Tendsto (fun n => f n z) atTop (𝓝 (a z)))
    (small : chartPi1 a =o[𝓝 0] fun z => radius z ^ (2:ℝ)) :
    ∀ ε > (0:ℝ), ∀ᶠ z : Chart d in 𝓝 0, ∀ δ > (0:ℝ), ∀ᶠ n in atTop,
      ‖chartPi1 (f n) z‖ ≤ ε * ‖radius z ^ (2:ℝ)‖ + δ := by
  intro ε hε
  filter_upwards [ball_mem_nhds (0 : Chart d) hL,small.bound hε] with z hz cap
  intro δ hδ
  have gap := cap.trans_lt (lt_add_of_pos_right _ hδ)
  exact ((tendsto_chartPi1 ct bd lim hz).norm.eventually_lt_const gap).mono fun _ h => h.le

end ThermalCrystals.Ground.JOrigin
