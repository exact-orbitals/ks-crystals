import ThermalCrystals.Ground.TheoremJLimit
import ThermalCrystals.Ground.OriginRowsLocal

noncomputable section
set_option autoImplicit false
open Metric Filter
open scoped Topology Asymptotics
namespace ThermalCrystals.Ground.JOrigin
open AxisBootstrap

variable {d : ℕ} {L : ℝ} {r : Row d L} {θ : ℕ → ℕ} {a : Chart d → ℂ}

private theorem row_uniform (ha : r.Limit θ a) :
    TendstoUniformlyOn (fun n => r.u (θ n)) a atTop (closedBall 0 L) := by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_closedBall (0 : Chart d) L)).mp
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  have ht : 0 < ε / 3 := by positivity
  have he : ∀ᶠ y in 𝓝[closedBall 0 L] x, ∀ j, dist (r.u j x) (r.u j y) < ε / 3 :=
    r.equi x hx _ (dist_mem_uniformity ht)
  have hc := Metric.tendsto_nhds.mp (ha.cont x hx) _ ht
  refine ⟨_,he.and hc,?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (ha.point x hx) _ ht] with n hn
  rintro y ⟨hey,hcy⟩
  refine (dist_triangle4 (a y) (a x) (r.u (θ n) x) (r.u (θ n) y)).trans_lt ?_
  rw [dist_comm (a x)]
  exact (add_lt_add (add_lt_add hcy hn) (hey (θ n))).trans_eq (by ring)

/-- A bounded linear factor in the receiver radius gains a half power
over the quadratic scale. The finite-row error is uniform in direction. -/
theorem Row.Limit.pair_small (ha : r.Limit θ a) (hL : 0 < L) (mono : StrictMono θ)
    {B : ℝ} (hB : 0 ≤ B) :
    ∀ ε > (0:ℝ), ∀ᶠ z : Chart d in 𝓝 0, ∀ δ > (0:ℝ), ∀ᶠ n in atTop,
      ∀ ω : sphere (0 : Phys) 1,
        B * ‖z.2‖ * ‖r.u (θ n) (z.1, ‖z.2‖ • (ω : Phys))‖ ≤ ε * ‖radius z ^ (2:ℝ)‖ + δ := by
  have small : (fun z : Chart d => B * ‖z.2‖ * ‖a z‖) =o[𝓝 0]
      fun z => radius z ^ (2:ℝ) := by
    have mixed := theoremJ_mixed_isLittleO_two' (d := d) (a := 3/2) (b := 1)
      (by norm_num) (by norm_num) (by norm_num)
    have prod := (ha.scalar hL mono).gain.small.norm_left.isBigO.mul
      (Asymptotics.isBigO_refl (fun z : Chart d => ‖z.2‖ ^ (1:ℝ)) (𝓝 0))
    refine ((prod.trans_isLittleO mixed).const_mul_left B).congr_left fun z => ?_
    rw [Real.rpow_one]
    ring
  intro ε hε
  obtain ⟨ρ,hρ,cap⟩ := Metric.mem_nhds_iff.mp (small.bound hε)
  filter_upwards [ball_mem_nhds (0 : Chart d) hL,ball_mem_nhds (0 : Chart d) hρ] with z hz hzρ
  intro δ hδ
  have hb : 0 ≤ B * ‖z.2‖ := mul_nonneg hB (norm_nonneg _)
  have hp : 0 < B * ‖z.2‖ + 1 := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (row_uniform ha) _ (div_pos hδ hp)] with n hn
  intro ω
  let w : Chart d := (z.1, ‖z.2‖ • (ω : Phys))
  have main : B * ‖z.2‖ * ‖a w‖ ≤ ε * ‖radius z ^ (2:ℝ)‖ := by
    have hw : B * ‖w.2‖ * ‖a w‖ ≤ ε * ‖radius w ^ (2:ℝ)‖ :=
      (Real.le_norm_self _).trans (cap (theoremJ_sphere_point_mem_ball hzρ ω))
    simpa only [w,radius,norm_smul,norm_norm,norm_eq_of_mem_sphere ω,mul_one] using hw
  have err := hn w (ball_subset_closedBall (theoremJ_sphere_point_mem_ball hz ω))
  have aux := dist_triangle (0 : ℂ) (a w) (r.u (θ n) w)
  rw [dist_zero_left,dist_zero_left] at aux
  refine (mul_le_mul_of_nonneg_left (aux.trans (add_le_add le_rfl err.le)) hb).trans ?_
  rw [mul_add]
  refine add_le_add main ?_
  rw [mul_div_assoc',div_le_iff₀ hp]
  linarith

end ThermalCrystals.Ground.JOrigin
