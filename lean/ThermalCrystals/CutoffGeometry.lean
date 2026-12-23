module

public import ThermalCrystals.CutoffCalculus
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! A smooth cutoff function that equals one on a ball and is supported in a given open set. -/

open MeasureTheory Set Metric
open scoped ContDiff Laplacian
@[expose] public noncomputable section
namespace ThermalCrystals.AdjointCoulomb

/-- If a closed ball lies in an open set `U`, there is a smooth function of compact support in `U`
that equals one on the ball and is bounded with its gradient and Laplacian. -/
theorem ball_cutoff {c : Phys} {r : ℝ} (hr : 0 < r) {U : Set Phys}
    (hU : IsOpen U) (hsub : closedBall c r ⊆ U) :
    ∃ χ : Phys → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      (∀ x ∈ closedBall c r, χ x = 1) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ x, |χ x| ≤ C ∧ ‖gradient χ x‖ ≤ C ∧ |Δ χ x| ≤ C := by
  obtain ⟨δ, hδ, hd⟩ := (isCompact_closedBall c r).exists_cthickening_subset_open hU hsub
  let b : ContDiffBump c := ⟨r, r + δ, hr, by linarith⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, ?_, ?_, ?_⟩
  · rw [b.tsupport_eq]
    have he := cthickening_closedBall hδ.le hr.le c
    rw [add_comm δ r] at he
    rw [← he]
    exact hd
  · intro x hx
    exact b.one_of_mem_closedBall hx
  · exact smooth_cutoff_bounds b.contDiff b.hasCompactSupport

end ThermalCrystals.AdjointCoulomb
