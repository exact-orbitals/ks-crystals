import ThermalCrystals.Ground.LiftBoxCut
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroG1Cut
import Mathlib.Data.Set.Finite.List
import ThermalCrystals.Ground.LiftMeasuredJet
import ThermalCrystals.Ground.LiftModeTerms
import ThermalCrystals.Ground.LiftPhysicalDriftBudget
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroG1Combine

/-! # X drift of a measured energy row

Take the derivatives on the measured value before the final X cutoff.
At degree zero the case p = 1 uses two measured derivatives. The
localization error and the Y flux have separate estimates.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped InnerProductSpace

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity

variable {n : ℕ} {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "Word" => List (Fin n)

def orderedDriftCost (p : ℕ) (κ c : ℝ) (b : Word → ℝ) (a : Word) : ℝ :=
  physicalDriftFactor κ a * sSup (b '' {v | v.length ≤ p+1}) +
    |κ^2/2| * b a + |c| * b a

/-- The value alone identifies the signed ordinary term. Every bound
uses the measured rows, so the norm of the observation does not enter. -/
theorem orderedDriftRows {p : ℕ} (hn : 2 < n) (short : 2*p < n)
    (J : E →L[ℝ] H) (P : H →L[ℝ] H) (w : energyGraph n J) (κ c : ℝ)
    {b : Word → ℝ} (paid : TopZeroHasRows (p+1) (P.compLpL 2 volume (energyValue J w)) b) :
    TopZeroHasRows p (m1ModeOrdinary J P w κ c) (orderedDriftCost p κ c b) := by
  obtain ⟨Z, base, grad, size⟩ := paid
  let T := fun a => ⇑(Z a)
  have jet : IsHilbertSobolevJet (p+1) T := ⟨fun _ _ => Lp.memLp _, grad⟩
  have first : IsHilbertSobolevJet 1 T :=
    ⟨fun _ _ => Lp.memLp _, fun a h => grad a (by omega)⟩
  have col (a : Word) : jetColumn (T a) = Z a := by simp [T, jetColumn, Lp.memLp]
  have val := base.symm.trans (col []).symm
  let B := sSup (b '' {v | v.length ≤ p+1})
  have bound (a : Word) (ha : a.length ≤ p+1) : ‖Z a‖ ≤ B :=
    (size a ha).trans (le_csSup ((List.finite_length_le (Fin n) (p+1)).image b).bddAbove
      ⟨a, ha, rfl⟩)
  have pos : 0 ≤ B := (norm_nonneg _).trans (bound [] (by simp))
  have budget (a : Word) (ha : a.length ≤ p+1) : (∫ x, ‖T a x‖^2) ≤ B^2 := by
    have eq : ‖Z a‖^2 = ∫ x, ‖T a x‖^2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      simp only [real_inner_self_eq_norm_sq, T]
    rw [← eq]
    exact pow_le_pow_left₀ (norm_nonneg _) (bound a ha) 2
  have low : TopZeroHasRows p (P.compLpL 2 volume (energyValue J w)) b :=
    ⟨Z, base, fun a h => grad a (by omega), fun a h => size a (by omega)⟩
  let G : Word → Space n → H := fun _ _ => 0
  let D := physicalDriftSource κ G T
  have src : IsHilbertSobolevJet p G := isHilbertSobolevJet_zero p
  have drift : TopZeroHasRows p (D []) (fun a =>
      physicalDriftFactor κ a * B + |κ^2/2| * b a) := by
    refine ⟨D, rfl, physicalDriftSource_subcritical (κ := κ) src jet (by omega) short, ?_⟩
    intro a ha
    have cost := physicalDriftSource_subcritical_bound κ B pos G T jet budget short a ha
    have zero : jetColumn (G a) = 0 := jetColumnZero
    rw [zero, norm_zero, zero_add, col] at cost
    exact cost.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (size a (by omega)) (abs_nonneg _)))
  rw [m1ModeOrdinary, m1_mode_x_drift hn κ J P w first val]
  exact topZero_rows_add drift (topZero_rows_smul c low)

/-- One retained or gained mixed jet pays the X term of any receiver
word through order two. At dimension 2d+3 the orders p=d and p=d+1
consume d+1 and d+2 measured derivatives respectively. -/
theorem orderedBoxDriftRows {p : ℕ} (hn : 2 < n) (short : 2*p < n)
    (ξ : Cutoff n) (η : Cutoff 3) (X : E →L[ℝ] Column 3 H)
    (P : Column 3 H →L[ℝ] Column 3 H) (w : energyGraph n X) (κ c : ℝ)
    {U : Word → List (Fin 3) → Space n × Phys → H} {D : ℝ}
    (jet : IsMixedSobolevJet (p+1) 2 U) (cap : mixedJetNormSq U (p+1) 2 ≤ D^2)
    (v : List (Fin 3)) (hv : v.length ≤ 2)
    (value : P.compLpL 2 volume (energyValue X w) = m1_box ξ η (U [] v)) :
    TopZeroHasRows p (m1ModeOrdinary X P w κ c)
      (orderedDriftCost p κ c (topZeroBoxCost ξ η |D|)) := by
  refine orderedDriftRows hn short X P w κ c (b := topZeroBoxCost ξ η |D|) ?_
  rw [value]
  exact topZero_mixed_rows_budget ξ η jet v hv (abs_nonneg D) (by rw [sq_abs]; exact cap)

end ThermalCrystals.Ground.ColdGain
