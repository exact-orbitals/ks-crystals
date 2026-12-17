import ThermalCrystals.Ground.ColdCrossing
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroG1Cut
import Mathlib.Data.Set.Finite.List
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroG1Combine

/-! # Ordered cutoffs and the last localization error

Weak uniqueness identifies the observed gradient before differentiation.
The observed value needs one more X order than the source.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity

variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "Word" => List (Fin n)

def orderedCutCost (p : ℕ) (χ : Cutoff n) (s : Word → ℝ) (a : Word) : ℝ :=
  topZeroCutCost χ a * sSup (s '' {v | v.length ≤ p})

/-- One finite maximum pays for all the terms of the X product rule. -/
theorem orderedCutRows {p : ℕ} (χ : Cutoff n) {S : Column n F} {s : Word → ℝ}
    (rows : TopZeroHasRows p S s) :
    TopZeroHasRows p (cutColumn χ S) (orderedCutCost p χ s) := by
  obtain ⟨Z, base, grad, size⟩ := rows
  have jet : IsHilbertSobolevJet p (fun a => ⇑(Z a)) := ⟨fun _ _ => Lp.memLp _, grad⟩
  have col (a : Word) : jetColumn (⇑(Z a)) = Z a := by simp [jetColumn, Lp.memLp]
  have bound (a : Word) (ha : a.length ≤ p) :
      ‖jetColumn (⇑(Z a))‖ ≤ sSup (s '' {v | v.length ≤ p}) := by
    rw [col]
    exact (size a ha).trans (le_csSup ((List.finite_length_le (Fin n) p).image s).bddAbove
      ⟨a, ha, rfl⟩)
  have cut := topZero_cut_rows_budget χ jet bound
  rw [col, base] at cut
  exact cut

def orderedErrorCost (p : ℕ) (χ : Cutoff n) (a : Word → ℝ) (v : Word) : ℝ :=
  ∑ i, (orderedCutCost p (cutDeriv i χ) (fun b => a (b ++ [i])) v +
    |(1/2 : ℝ)| * orderedCutCost p (cutDeriv i (cutDeriv i χ)) a v)

/-- The cost of differentiating the commutator uses [j,i] in that order. -/
theorem orderedChartError {p : ℕ} {I : F →L[ℝ] H} (P : Gate I)
    (χ : Cutoff n) (w : energyGraph n I) {a : Word → ℝ}
    (paid : TopZeroHasRows (p+1) (P.observe.compLpL 2 volume (energyValue I w)) a) :
    TopZeroHasRows p (P.observe.compLpL 2 volume (chartError I χ w))
      (orderedErrorCost p χ a) := by
  obtain ⟨U, base, grad, size⟩ := paid
  have val : TopZeroHasRows p (P.observe.compLpL 2 volume (energyValue I w)) a :=
    ⟨U, base, fun v h => grad v (by omega), fun v h => size v (by omega)⟩
  have dx (i : Fin n) : TopZeroHasRows p (P.observe.compLpL 2 volume (energyGradient I i w))
      (fun v => a (v ++ [i])) := by
    have same := GraphTransport.gradient_eq (df := fun j => U [j])
      (dg := fun j => P.observe.compLpL 2 volume (energyGradient I j w))
      (grad [] (by simp))
      (weakGradient_fiber P.observe _ (fun j => energyGradient I j w)
        (energyValue_gradient I w)) base i
    exact ⟨fun v => U (v ++ [i]), same,
      fun v h => grad (v ++ [i]) (by rw [List.length_append]; exact Nat.succ_lt_succ h),
      fun v h => size (v ++ [i]) (by rw [List.length_append]; exact Nat.succ_le_succ h)⟩
  simp only [chartError, map_sum, map_add, map_smul, cutColumn_compLp]
  exact topZero_rows_sum _
    (fun i v => orderedCutCost p (cutDeriv i χ) (fun b => a (b ++ [i])) v +
      |(1/2 : ℝ)| * orderedCutCost p (cutDeriv i (cutDeriv i χ)) a v)
    (fun i => topZero_rows_add (orderedCutRows (cutDeriv i χ) (dx i))
      (topZero_rows_smul (1/2) (orderedCutRows (cutDeriv i (cutDeriv i χ)) val)))

end ThermalCrystals.Ground.ColdGain
