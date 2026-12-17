import ThermalCrystals.Ground.LiftRowBounds
import ThermalCrystals.Ground.LiftPhysicalDriftSource

/-! # Linear combinations of the controlled X rows on a receiver chart -/

noncomputable section
open MeasureTheory

namespace ThermalCrystals.Ground.LiftRegularity
open private gradient_add gradient_smul gradient_sum from ThermalCrystals.Ground.LiftPhysicalDriftSource

variable {n p : ℕ} {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    {u v : Column n H} {a b : List (Fin n) → ℝ}

theorem topZero_rows_add (hu : TopZeroHasRows p u a) (hv : TopZeroHasRows p v b) :
    TopZeroHasRows p (u + v) (fun w => a w + b w) := by
  obtain ⟨U, eu, gu, nu⟩ := hu
  obtain ⟨V, ev, gv, nv⟩ := hv
  exact ⟨fun w => U w + V w, congrArg₂ (· + ·) eu ev,
    fun w h => gradient_add (gu w h) (gv w h),
    fun w h => (norm_add_le ..).trans (add_le_add (nu w h) (nv w h))⟩

theorem topZero_rows_smul (t : ℝ) (hu : TopZeroHasRows p u a) :
    TopZeroHasRows p (t • u) (fun w => |t| * a w) := by
  obtain ⟨U, eu, gu, nu⟩ := hu
  refine ⟨fun w => t • U w, congrArg (t • ·) eu, fun w h => gradient_smul t (gu w h), ?_⟩
  intro w h
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (nu w h) (abs_nonneg t)

theorem topZero_rows_sub (hu : TopZeroHasRows p u a) (hv : TopZeroHasRows p v b) :
    TopZeroHasRows p (u - v) (fun w => a w + b w) := by
  simpa only [neg_one_smul, abs_neg, abs_one, one_mul, sub_eq_add_neg] using
    topZero_rows_add hu (topZero_rows_smul (-1) hv)

theorem topZero_rows_sum {ι : Type*} [Fintype ι] (f : ι → Column n H)
    (cost : ι → List (Fin n) → ℝ) (row : ∀ i, TopZeroHasRows p (f i) (cost i)) :
    TopZeroHasRows p (∑ i, f i) (fun w => ∑ i, cost i w) := by
  classical
  unfold TopZeroHasRows at row
  choose U eq weak size using row
  refine ⟨fun w => ∑ i, U i w, Finset.sum_congr rfl (fun i _ => eq i), ?_, ?_⟩
  · intro w h
    exact gradient_sum Finset.univ (fun i => U i w) (fun i j => U i (j :: w))
      (fun i _ => weak i w h)
  · intro w h
    exact (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => size i w h)

theorem topZero_rows_fiber (L : H →L[ℝ] K) {D : ℝ} (hL : ‖L‖ ≤ D)
    (hu : TopZeroHasRows p u a) :
    TopZeroHasRows p (L.compLpL 2 volume u) (fun w => D * a w) := by
  obtain ⟨U, eu, gu, nu⟩ := hu
  exact ⟨fun w => L.compLpL 2 volume (U w), congrArg (L.compLpL 2 volume) eu,
    fun w h => weakGradient_fiber L (U w) (fun j => U (j :: w)) (gu w h),
    fun w h => (L.norm_compLp_le (U w)).trans
      (mul_le_mul hL (nu w h) (norm_nonneg _) ((norm_nonneg L).trans hL))⟩

end ThermalCrystals.Ground.LiftRegularity
