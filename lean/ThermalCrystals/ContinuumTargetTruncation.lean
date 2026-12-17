import ThermalCrystals.NearbyResolventLevels

/-! The nearby-bottom-orbital iteration uses its energy estimate only
between the initial Chebyshev level and a fixed terminal level. -/

open MeasureTheory Filter Set
noncomputable section
namespace ThermalCrystals.ContinuumTarget
open Nearby

/-- A local recurrence on a finite strip of levels suffices, even when
the upper endpoint is required to be below one in the weak equation. -/
theorem zero_mass_on_level_interval {M : ℝ → ℝ} (hm : Antitone M)
    (hn : ∀ a, 0 ≤ M a) {q t G : ℝ} (h0 : M q ≤ 1) (hG : 0 ≤ G) (ht : 512*G < t)
    (step : ∀ a b : ℝ, q ≤ a → a < b → b ≤ q+t →
      (b-a)^2 * (M b)^(8/9:ℝ) ≤ G^2*M a) : M (q+t) = 0 := by
  let N (x : ℝ) := if x ≤ t then M (q+x) else 0
  have nt : 0 ≤ t := (mul_nonneg (by norm_num) hG).trans ht.le
  have non (x) : 0 ≤ N x := by dsimp [N]; split_ifs; exacts [hn _,le_rfl]
  have anti : Antitone N := by
    intro a b ab
    by_cases h : b ≤ t
    · simpa only [N,ite_eq_left h,ite_eq_left (ab.trans h)] using hm (add_le_add_right ab q)
    · rw [show N b = 0 from ite_eq_right h]; exact non a
  have bound (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) :
      (b-a)^2*(N b)^(8/9:ℝ) ≤ G^2*N a := by
    by_cases hb : b ≤ t
    · rw [show N b = _ from ite_eq_left hb,show N a = _ from ite_eq_left (hab.le.trans hb)]
      simpa only [add_sub_add_left_eq_sub] using step (q+a) (q+b)
        (le_add_of_nonneg_right ha) (add_lt_add_right hab q) (add_le_add_right hb q)
    · rw [show N b = 0 from ite_eq_right hb,Real.zero_rpow (by norm_num : (8/9:ℝ) ≠ 0),mul_zero]
      exact mul_nonneg (sq_nonneg _) (non a)
  have initial : N 0 ≤ 1 := by simpa only [N,ite_eq_left nt,add_zero] using h0
  simpa only [N,ite_eq_left le_rfl] using zero_mass_of_level_recurrence anti non initial hG bound ht

end ThermalCrystals.ContinuumTarget
