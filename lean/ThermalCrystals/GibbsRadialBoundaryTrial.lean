module

public import ThermalCrystals.BumpProfile

/-! The radius over which an electron in a ball is spread: half its distance to the boundary, but
at most a fixed length. -/

@[expose] public noncomputable section
open MeasureTheory Finset Set RealAnalysis.H1
namespace ThermalCrystals.Crowding

/-- Half the distance from `y` to the sphere of radius `Rout` about `z`, or `W r` if that is
smaller. -/
def clippedRadius (z : Phys) (Rout W r : ℝ) (y : Phys) : ℝ :=
  min (tagRadius z Rout y) (W*r)

theorem continuous_clippedRadius (z : Phys) (Rout W r : ℝ) :
    Continuous (clippedRadius z Rout W r) := by
  unfold clippedRadius tagRadius
  fun_prop

theorem clippedRadius_core {z y : Phys} {Rout W r : ℝ}
    (hy : ‖y-z‖ ≤ 2*r) (hR : (2*W+2)*r ≤ Rout) :
    clippedRadius z Rout W r y = W*r := by
  apply min_eq_right
  unfold tagRadius
  linarith only [hy, show 2*(W*r)+2*r ≤ Rout by linarith [hR]]

/-- A spread electron stays inside the ball, at distance at least its radius `a` from the
boundary. -/
theorem clippedRoot_support {u : Phys → ℝ} (hu : UnitBump u) {z y : Phys} {Rout W r : ℝ}
    (ha : 0 < clippedRadius z Rout W r y) :
    tsupport (bumpRoot u (clippedRadius z Rout W r y) y) ⊆
      Metric.closedBall z (Rout-clippedRadius z Rout W r y) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  let a := clippedRadius z Rout W r y
  have hu' : u (a⁻¹ • (x-y)) ≠ 0 := by
    intro eq
    exact hx (by change Real.sqrt ((a^3)⁻¹) * u (a⁻¹ • (x-y)) = 0; rw [eq,mul_zero])
  have hb := hu.root_test.2.2 (subset_tsupport u hu')
  rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),
    ← div_eq_inv_mul] at hb
  have hxy : ‖x-y‖ < a := by simpa using (div_lt_iff₀ ha).mp hb
  have half : a ≤ (Rout-‖y-z‖)/2 := min_le_left _ _
  rw [Metric.mem_closedBall,dist_eq_norm]
  change ‖x-z‖ ≤ Rout-a
  have triangle := dist_triangle x y z
  simp only [dist_eq_norm] at triangle
  linarith

end ThermalCrystals.Crowding
