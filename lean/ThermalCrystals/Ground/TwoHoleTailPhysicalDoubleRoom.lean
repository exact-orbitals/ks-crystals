import ThermalCrystals.Ground.TwoHoleTailPhysicalPadCutoff

/-! Shrink the common shift radius before selecting the pad
constants. This uses only the native radius and the finite depth. -/

noncomputable section

open Metric

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

theorem physical_double_room {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (top : ℕ) :
    ∃ h₀ > (0:ℝ), h₀ ≤ r ∧ h₀ ≤ b/32 ∧ (2*(top:ℝ)+2)*h₀ ≤ b/4 ∧
      ∀ h k : Phys, ‖h‖ < h₀/2 → ‖k‖ < h₀/2 →
        ‖h‖ < r ∧ ‖k‖ < r ∧ ‖h‖ + ‖k‖ < h₀ ∧ 31*b/32 + ‖k‖ + ‖h‖ ≤ b ∧
        ∀ y : Phys, ‖y‖ ≤ b/4 → ‖y+h‖ < b/2 ∧ ‖y+k‖ < b/2 ∧ ‖y+h+k‖ < b/2 := by
  let h₀ := min r (min (b / (8*((top:ℝ)+1))) (b/32))
  have pos : 0 < h₀ := by unfold h₀; positivity
  have old : h₀ ≤ r := min_le_left _ _
  have budget : h₀ ≤ b / (8*((top:ℝ)+1)) := (min_le_right _ _).trans (min_le_left _ _)
  have small : h₀ ≤ b/32 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨h₀, pos, old, small, ?_, ?_⟩
  · have lim := (le_div_iff₀ (by positivity : 0 < 8*((top:ℝ)+1))).mp budget
    linarith
  · intro h k hh hk
    refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
    intro y hy
    have yh : ‖y+h‖ < b/2 := (norm_add_le y h).trans_lt (by linarith)
    have yk : ‖y+k‖ < b/2 := (norm_add_le y k).trans_lt (by linarith)
    exact ⟨yh, yk, (norm_add_le (y+h) k).trans_lt (by linarith [norm_add_le y h])⟩

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain
