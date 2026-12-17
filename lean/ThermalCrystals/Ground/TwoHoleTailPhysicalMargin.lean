import ThermalCrystals.Ground.TwoHoleTailPads
import ThermalCrystals.Ground.PhysicalConormalFlexibleCut

/-!
# The transverse margin of a shifted pad cutoff

`physical_shift_full_dom` needs the wider transverse cutoff `b` to be one on a neighbourhood of the
support of the shifted inner cutoff `a (· - s)`:
`a_s b = a_s`, `a_s ∂_i b = 0` and `(∂_i a_s) b = ∂_i a_s`. `shifted_margin` gives all three when
`a` vanishes outside the ball of radius `ρ`, `b` is one on the open ball of radius `ρ'`, and
`ρ + ‖s‖ < ρ'`.

For the radial pads `χ_j = variableRadialCut ((2j+1) h₀) ((2j+2) h₀)` with `h₀ = t / (2 (N + 2))`,
the room between pad `j` and pad `j+1` is exactly
`h₀`, so every shift with `‖s‖ < h₀` is admissible (`radial_pad_shift_margin`). This is the budget
for the step sequence: steps `h_k` with `|h_k| < h₀`.
-/

noncomputable section

open MeasureTheory Set Metric Filter
open scoped ContDiff Topology

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

open ThermalCrystals.Ground.ColumnEngine.ConormalInteriorStep

/-- **The shifted margin.** If `a` vanishes outside `closedBall 0 ρ`, `b` is one on `ball 0 ρ'`
and `ρ + ‖s‖ < ρ'`, then `b` is one on a neighbourhood of the support of `a (· - s)`. -/
theorem shifted_margin (a b : Phys → ℝ) {ρ ρ' : ℝ} (s : Phys)
    (supp_a : ∀ y, a y ≠ 0 → ‖y‖ ≤ ρ) (one_b : ∀ y, ‖y‖ < ρ' → b y = 1) (room : ρ + ‖s‖ < ρ') :
    (∀ y, a (y - s) * b y = a (y - s)) ∧
    (∀ y i, a (y - s) * cutoffPartial b i y = 0) ∧
    (∀ y i, cutoffPartial (fun z => a (z - s)) i y * b y = cutoffPartial (fun z => a (z - s)) i y) := by
  -- points near the shifted support lie in the plateau of `b`
  have inside : ∀ y, ‖y - s‖ ≤ ρ → ‖y‖ < ρ' := fun y hy => by
    have t : ‖y‖ ≤ ‖s‖ + ‖y - s‖ := by
      calc ‖y‖ = ‖s + (y - s)‖ := by rw [add_sub_cancel]
        _ ≤ ‖s‖ + ‖y - s‖ := norm_add_le _ _
    linarith
  have tsupp : tsupport (fun z => a (z - s)) ⊆ {y | ‖y - s‖ ≤ ρ} := by
    apply closure_minimal
    · intro y hy
      exact supp_a (y - s) hy
    · exact isClosed_le (continuous_id.sub continuous_const).norm continuous_const
  have flatb : ∀ y, ‖y‖ < ρ' → fderiv ℝ b y = 0 := by
    intro y hy
    have ev : b =ᶠ[𝓝 y] fun _ => (1:ℝ) := by
      filter_upwards [isOpen_lt continuous_norm continuous_const |>.mem_nhds hy] with z hz
      exact one_b z hz
    rw [ev.fderiv_eq]
    exact fderiv_const_apply _
  refine ⟨fun y => ?_, fun y i => ?_, fun y i => ?_⟩
  · by_cases h : a (y - s) = 0
    · rw [h, zero_mul]
    · rw [one_b y (inside y (supp_a _ h)), mul_one]
  · by_cases h : a (y - s) = 0
    · rw [h, zero_mul]
    · simp only [cutoffPartial, flatb y (inside y (supp_a _ h)), ContinuousLinearMap.zero_apply,
        mul_zero]
  · by_cases h : fderiv ℝ (fun z => a (z - s)) y = 0
    · simp only [cutoffPartial, h, ContinuousLinearMap.zero_apply, zero_mul]
    · have mem : y ∈ tsupport (fun z => a (z - s)) := support_fderiv_subset ℝ h
      rw [one_b y (inside y (tsupp mem)), mul_one]

/-- **Radial pad margin.** For the radial pad cutoffs `χ_j = variableRadialCut ((2j+1)h₀) ((2j+2)h₀)`,
pad `j+1` is one on a neighbourhood of pad `j` shifted by any `s` with `‖s‖ < h₀`. -/
theorem radial_pad_shift_margin {h₀ : ℝ} (hh₀ : 0 < h₀) (j : ℕ) (s : Phys) (hs : ‖s‖ < h₀) :
    let a := fun y : Phys => variableRadialCut ((2*(j:ℝ)+1)*h₀) ((2*(j:ℝ)+2)*h₀) ‖y‖
    let b := fun y : Phys => variableRadialCut ((2*((j+1:ℕ):ℝ)+1)*h₀) ((2*((j+1:ℕ):ℝ)+2)*h₀) ‖y‖
    (∀ y, a (y - s) * b y = a (y - s)) ∧
    (∀ y i, a (y - s) * cutoffPartial b i y = 0) ∧
    (∀ y i, cutoffPartial (fun z => a (z - s)) i y * b y = cutoffPartial (fun z => a (z - s)) i y) := by
  intro a b
  have j0 : (0:ℝ) ≤ j := j.cast_nonneg
  refine shifted_margin a b (ρ := (2*(j:ℝ)+2)*h₀) (ρ' := (2*((j+1:ℕ):ℝ)+1)*h₀) s ?_ ?_ ?_
  · intro y hy
    by_contra k
    exact hy (variableRadialCut_outer (by nlinarith) (le_of_lt (not_le.mp k)))
  · intro y hy
    exact variableRadialCut_core (by push_cast; nlinarith) hy.le
  · push_cast
    nlinarith

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain
