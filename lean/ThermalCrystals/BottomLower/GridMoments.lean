import ThermalCrystals.BottomLower.Moments
import ThermalCrystals.BottomLower.Occupation
open MeasureTheory Filter Set Topology
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.BottomLower

/-- Uniformity survives finite positive grid averaging: the scalar constant depends
only on β,q,r, not on the grid or its energies. All orbital sums are summable. -/
theorem grid_thermal_moment_bound {β q r : ℝ} (hβ : 0 < β) (hq : q < 1)
    (hr : 0 ≤ r) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : Type*) [Fintype J]
      (w : J → ℝ) (ε : J → ℕ → ℝ) (M : ℝ),
      (∀ j, 0 ≤ w j) →
      (∀ j, Summable fun i => fd β 0 (ε j i) ^ q) →
      (∑ j, w j * ∑' i, fd β 0 (ε j i) ^ q) ≤ M →
      (∀ j, Summable fun i => fd β 0 (ε j i) * max (ε j i) 0 ^ r) ∧
      (∑ j, w j * ∑' i, fd β 0 (ε j i) * max (ε j i) 0 ^ r) ≤ C * M := by
  obtain ⟨C, hC, hscalar⟩ := fd_positive_moment_bound hβ hq hr
  refine ⟨C, hC, fun J _ w ε M hw hs hM => ?_⟩
  have hsum (j : J) : Summable fun i => fd β 0 (ε j i) * max (ε j i) 0 ^ r :=
    Summable.of_nonneg_of_le
      (fun i => mul_nonneg (fd_pos β 0 (ε j i)).le (Real.rpow_nonneg (le_max_right _ _) _))
      (fun i => hscalar (ε j i)) ((hs j).mul_left C)
  refine ⟨hsum, ?_⟩
  calc
    _ ≤ ∑ j, w j * (C * ∑' i, fd β 0 (ε j i) ^ q) := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left
        (((hsum j).tsum_le_tsum (fun i => hscalar (ε j i)) ((hs j).mul_left C)).trans_eq
          ((hs j).tsum_mul_left C)) (hw j)
    _ = C * (∑ j, w j * ∑' i, fd β 0 (ε j i) ^ q) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ C * M := mul_le_mul_of_nonneg_left hM hC

end ThermalCrystals.BottomLower
