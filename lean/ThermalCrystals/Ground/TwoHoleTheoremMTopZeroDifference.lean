import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroDifferenceRows
import ThermalCrystals.Ground.LiftChartCommutator

/-! # A bottom-row difference test at the entire top X word -/

noncomputable section
open MeasureTheory Filter ContinuousLinearMap
open scoped Topology InnerProductSpace

namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {F H Y : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private abbrev xAxis (j : Fin n) : Space n := EuclideanSpace.single j 1

/-- Take the ordered differences in the form graph of the bottom state.
Every fixed-step vector exists, regardless of higher form regularity. -/
def orderedGraphDifference (I : F →L[ℝ] H) (a : List (Fin n))
    (h : ℝ) (w : energyGraph n I) : energyGraph n I :=
  match a with
  | [] => w
  | j :: b => orderedGraphDifference I b h (energyDifference I (xAxis j) h w)

theorem orderedGraphDifference_value (I : F →L[ℝ] H) (a : List (Fin n))
    (h : ℝ) (w : energyGraph n I) :
    energyValue I (orderedGraphDifference I a h w) = orderedDifference a h (energyValue I w) := by
  induction a generalizing w with
  | nil => rfl
  | cons j b ih =>
    rw [orderedGraphDifference, orderedDifference_cons, ih, energyDifference_value]

theorem orderedDifference_fiber (P : H →L[ℝ] Y) (a : List (Fin n))
    (h : ℝ) (w : Column n H) :
    P.compLpL 2 volume (orderedDifference a h w) =
      orderedDifference a h (P.compLpL 2 volume w) := by
  induction a generalizing w with
  | nil => rfl
  | cons j b ih =>
    rw [orderedDifference_cons, orderedDifference_cons, ih, difference_fiber]

omit [CompleteSpace H] in
theorem orderedDifference_snoc (a : List (Fin n)) (j : Fin n) (h : ℝ) (w : Column n H) :
    orderedDifference (a ++ [j]) h w = difference (xAxis j) h (orderedDifference a h w) := by
  induction a generalizing w with
  | nil => rfl
  | cons i b ih =>
    simp only [List.cons_append, orderedDifference_cons, ih]

private theorem orderedGraphDifference_snoc (I : F →L[ℝ] H) (a : List (Fin n))
    (j : Fin n) (h : ℝ) (w : energyGraph n I) :
    orderedGraphDifference I (a ++ [j]) h w = energyDifference I (xAxis j) h (orderedGraphDifference I a h w) := by
  induction a generalizing w with
  | nil => rfl
  | cons i b ih =>
    simp only [List.cons_append, orderedGraphDifference, ih]

/-- Localize the original squared-gate test while retaining a once-gated RHS.
All localization errors here are observations of the kinetic column. -/
theorem topZero_localized_once_gated (I : F →L[ℝ] H) (A : F →L[ℝ] F)
    (K : H →L[ℝ] H) (compat : I.comp A = K.comp I) (sym : K.toLinearMap.IsSymmetric)
    (χ : Cutoff n) (w : energyGraph n I) (G : Column n H)
    (law : ∀ t : energyGraph n I,
      inner ℝ w (cutEnergy I χ (transverseMask I A K compat (transverseMask I A K compat t))) =
        inner ℝ G (energyValue I (cutEnergy I χ (transverseMask I A K compat t)))) (t : energyGraph n I) :
    inner ℝ (cutEnergy I χ w) (transverseMask I A K compat (transverseMask I A K compat t)) =
      inner ℝ (cutColumn χ G - K.compLpL 2 volume (chartError I χ w))
        (energyValue I (transverseMask I A K compat t)) := by
  rw [chart_energy_commutator, law, inner_sub_left]
  congr 1
  · rw [cutEnergy_value, cutColumn_symmetric]
  · rw [transverseMask_value, symmetric_column_pair K sym]

end ThermalCrystals.Ground.LiftRegularity
