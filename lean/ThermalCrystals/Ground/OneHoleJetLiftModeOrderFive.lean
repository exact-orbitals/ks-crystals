import ThermalCrystals.Ground.OneHoleJetLiftModeOrderOps
import ThermalCrystals.Ground.OneHoleJetLiftModeRadialGradient

/-! # From five Cartesian derivatives to five lifted derivatives

The odd base is the actual radial derivative of the twice shifted
column. Neither shifted equation requires any particular chart or gate.
-/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local instance : InnerProductSpace ℝ H := InnerProductSpace.complexToReal

def oneHoleTraceCost (B : ℝ) : ℝ := B + (1/2:ℝ)*(3*B)

/-- Taking a shifted Cartesian trace spends two orders. -/
theorem oneHole_order_trace (s : ℕ) (u : Column 3 H) {B : ℝ}
    (h : OneHoleModeOrder (s+2) u B) :
    ∃ (g : Fin 3 → Column 3 H) (p : Fin 3 → Fin 3 → Column 3 H),
      HasHilbertWeakGradientN u (fun i => g i) ∧
      (∀ i, HasHilbertWeakGradientN (g i) (fun j => p i j)) ∧
      OneHoleModeOrder s (oneHoleShiftedTrace u p) (oneHoleTraceCost B) := by
  have base := oneHole_order_down (oneHole_order_down h)
  rw [OneHoleModeOrder] at h
  obtain ⟨_,g,weak,rows⟩ := h
  have row (i : Fin 3) : ∃ f : Fin 3 → Column 3 H,
      HasHilbertWeakGradientN (g i) (fun j => f j) ∧ ∀ j, OneHoleModeOrder s (f j) B := by
    have e := rows i
    rw [OneHoleModeOrder] at e
    exact e.2
  choose p grad bound using row
  refine ⟨g,p,weak,grad,?_⟩
  have tr := oneHole_order_sum_three (fun i => p i i) (fun i => bound i i)
  have step := oneHole_order_plus base (oneHole_order_scale tr (-(1/2:ℝ)))
  rw [neg_smul,← sub_eq_add_neg,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at step
  exact step

variable [TopologicalSpace.SeparableSpace H]

end ThermalCrystals.Ground.LiftRegularity
