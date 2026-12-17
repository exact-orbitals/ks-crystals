import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroG1Rows
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroG1Combine
import ThermalCrystals.Ground.LiftRadialDriftColumnGradient
import ThermalCrystals.Ground.LiftPhysicalEnergyStep

/-! # The ordered subcritical X drift with the two spatial cutoffs -/

noncomputable section
open MeasureTheory Filter
open scoped BoundedContinuousFunction

namespace ThermalCrystals.Ground.LiftRegularity
open private column_norm_sq from ThermalCrystals.Ground.LiftPhysicalDriftBudget

variable {n p : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Sum the absolute coefficient over the finite tree of words. -/
def topZeroWordSum : ℕ → (List (Fin n) → ℝ) → ℝ
  | 0, f => |f []|
  | k+1, f => |f []| + ∑ i : Fin n, topZeroWordSum k (fun w => f (i :: w))

private theorem total_nonneg (k : ℕ) (f : List (Fin n) → ℝ) : 0 ≤ topZeroWordSum k f := by
  induction k generalizing f with
  | zero => exact abs_nonneg _
  | succ k ih =>
    rw [topZeroWordSum]
    exact add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => ih _)

private theorem term_le_total (k : ℕ) (f : List (Fin n) → ℝ) (b : List (Fin n))
    (h : b.length ≤ k) : f b ≤ topZeroWordSum k f := by
  induction k generalizing f b with
  | zero =>
    have : b = [] := by simpa using h
    subst b
    exact le_abs_self _
  | succ k ih =>
    rw [topZeroWordSum]
    cases b with
    | nil =>
      exact (le_abs_self _).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => total_nonneg _ _))
    | cons i b =>
      have hb : b.length ≤ k := by simpa using h
      apply le_trans (ih (fun w => f (i :: w)) b hb)
      apply le_trans _ (le_add_of_nonneg_left (abs_nonneg _))
      exact Finset.single_le_sum (fun _ _ => total_nonneg _ _) (Finset.mem_univ i)

def topZeroDriftBudget (n p : ℕ) (κ C : ℝ) : ℝ :=
  topZeroWordSum p (fun w : List (Fin n) => physicalDriftFactor κ w * C + |κ^2 / 2| * C)

end ThermalCrystals.Ground.LiftRegularity
