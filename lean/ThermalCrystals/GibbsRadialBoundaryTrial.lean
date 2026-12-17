import ThermalCrystals.BlobBudget

/-! # Boundary-compatible widths for the gated radial trial density -/
noncomputable section
open MeasureTheory Finset Set RealAnalysis.H1
namespace ThermalCrystals.BlobBudget

/-- Clip at a common interior width while preserving the half-distance to the boundary. -/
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

/-- At all gated scales the shell has strict upper endpoint at most two.
Clipping larger normalized widths at any level at least two preserves the gate. -/
theorem GatedRadii.clip {n : ℕ} {a : Fin n → ℝ} {r K B D c W : ℝ}
    (h : GatedRadii a r K B D c) (hW : 2 ≤ W) :
    GatedRadii (fun i => min (a i) (W*r)) r K B D c := by
  classical
  have hr := h.radius_pos
  have hk : 0 < K := by linarith [h.crowd_ge_four]
  have hcap : W*r/r = W := by field_simp
  refine { h with gap := ?_, shell := ?_ }
  · intro i
    by_cases hi : a i ≤ W*r
    · simpa [min_eq_left hi] using h.gap i
    · rw [min_eq_right (le_of_not_ge hi),hcap]
      exact ((div_le_one hk).2 (by linarith [h.gap_factor_le_one,h.crowd_ge_four])).trans (by linarith)
  · intro j hj
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (h.shell j hj)
    intro i hi
    obtain ⟨_,lo,up⟩ := Finset.mem_filter.mp hi
    have bound : (c/K)*2^(j+1) ≤ W := by rw [pow_succ,← mul_assoc]; linarith
    have hsmall : a i ≤ W*r := by
      by_contra! big
      rw [min_eq_right big.le,hcap] at up
      exact (not_lt_of_ge bound) up
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [min_eq_left hsmall] using lo,
      by simpa [min_eq_left hsmall] using up⟩

/-- Even the closed support stays a positive tag width away from the gate boundary. -/
theorem clippedRoot_support {u : Phys → ℝ} (hu : UnitBlob u) {z y : Phys} {Rout W r : ℝ}
    (ha : 0 < clippedRadius z Rout W r y) :
    tsupport (blobRoot u (clippedRadius z Rout W r y) y) ⊆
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

end ThermalCrystals.BlobBudget
