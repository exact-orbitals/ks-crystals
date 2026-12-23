module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Supports of products of difference quotients

The adjoint of a product of difference quotients of a function on `ℝⁿ` uses finitely many translates
of the function. If the function has compact support `C`, the translates are supported in a compact
set that stays within the sum of the step lengths of `C`. -/

@[expose] public noncomputable section

open Set Metric

namespace ThermalCrystals.Ground.LiftRegularity

local notation "Euc" n => EuclideanSpace ℝ (Fin n)

/-- A step of a difference quotient: a coordinate direction and a signed length. -/
abbrev CoordinateStep (n : ℕ) := Fin n × ℝ

variable {n : ℕ}

/-- The displacement of a step. -/
def CoordinateStep.shift (s : CoordinateStep n) : Euc n :=
  s.2 • EuclideanSpace.single s.1 (1 : ℝ)

/-- Closed supports obtained by the shifts in the backward quotient. -/
def adjointSupport : List (CoordinateStep n) → Set (Euc n) → Set (Euc n)
  | [], C => C
  | s :: ss, C => let B := adjointSupport ss C; B ∪ (fun z => z + s.shift) '' B

theorem adjointSupport_compact (ss : List (CoordinateStep n)) {C : Set (Euc n)}
    (hC : IsCompact C) : IsCompact (adjointSupport ss C) := by
  induction ss with
  | nil => exact hC
  | cons s ss h => exact h.union (h.image (continuous_id.add continuous_const))

/-- All translates fit in a collar of width the sum of the shift lengths. -/
theorem mem_adjointSupport_dist (ss : List (CoordinateStep n)) {C : Set (Euc n)}
    {z : Euc n} (hz : z ∈ adjointSupport ss C) :
    ∃ c ∈ C, dist z c ≤ (ss.map fun s => ‖s.shift‖).sum := by
  induction ss generalizing z with
  | nil =>
    exact ⟨z, hz, by simp⟩
  | cons s ss ih =>
    change z ∈ adjointSupport ss C ∪ (fun x => x + s.shift) '' adjointSupport ss C at hz
    rcases hz with hz | ⟨x, hx, rfl⟩
    · obtain ⟨c, hc, hdist⟩ := ih hz
      refine ⟨c, hc, hdist.trans ?_⟩
      simpa only [List.map_cons, List.sum_cons] using le_add_of_nonneg_left (norm_nonneg s.shift)
    · obtain ⟨c, hc, hdist⟩ := ih hx
      refine ⟨c, hc, (dist_triangle (x + s.shift) x c).trans ?_⟩
      rw [dist_eq_norm (x + s.shift) x, add_sub_cancel_left, List.map_cons, List.sum_cons]
      exact add_le_add_right hdist _

/-- If `U` contains the closed balls of radius `r` about the points of `C`, and the step lengths add
up to at most `r`, then all translates of `C` lie in `U`. -/
theorem adjointSupport_subset_of_collar (ss : List (CoordinateStep n))
    {C U : Set (Euc n)} {r : ℝ} (hss : (ss.map fun s => ‖s.shift‖).sum ≤ r)
    (hU : ∀ c ∈ C, closedBall c r ⊆ U) : adjointSupport ss C ⊆ U := by
  intro z hz
  obtain ⟨c, hc, hd⟩ := mem_adjointSupport_dist ss hz
  exact hU c hc (hd.trans hss)

end ThermalCrystals.Ground.LiftRegularity
