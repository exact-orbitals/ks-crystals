import ThermalCrystals.Ground.LiftSignedRows

/-! # One more X derivative from the localized signed equation

The signed equation is tested on the original energy graph. The
last measured derivative becomes an energy value by ordered
differences, and its gradient extends the same measured rows.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity

variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "Word" => List (Fin n)

/-- At the new order use the energy bound of the shorter word. -/
def nextCost (p : ℕ) (u c : Word → ℝ) : Word → ℝ
  | [] => u []
  | i :: a => if a.length < p then u (i::a) else Real.sqrt 2 * c (a.take p)

/-- Keep the measured rows through order p and extend them by taking
the gradient of each last energy lift. -/
theorem nextRows {p : ℕ} (I : F →L[ℝ] H) (z : Word → energyGraph n I)
    {f : Column n H} {u c : Word → ℝ} (eu : energyValue I (z []) = f)
    (du : ∀ a, a.length < p → HasHilbertWeakGradientN (energyValue I (z a))
      (fun i => energyValue I (z (i::a))))
    (nu : ∀ a, a.length ≤ p → ‖energyValue I (z a)‖ ≤ u a)
    (size : ∀ a, a.length ≤ p → ‖z a‖ ≤ c a) :
    TopZeroHasRows (p+1) f (nextCost p u c) := by
  let V : Word → Column n H
    | [] => energyValue I (z [])
    | i :: a => if a.length < p then energyValue I (z (i::a)) else energyGradient I i (z a)
  have read (a : Word) (ha : a.length ≤ p) : V a = energyValue I (z a) := by
    cases a with
    | nil => rfl
    | cons i a => simp only [V, if_pos (show a.length < p from ha)]
  refine ⟨V, eu, ?_, ?_⟩
  · intro a ha
    rw [read a (Nat.le_of_lt_succ ha)]
    by_cases h : a.length < p
    · simpa only [V, if_pos h] using du a h
    · simpa only [V, if_neg h] using energyValue_gradient I (z a)
  · intro a ha
    cases a with
    | nil => exact nu [] (by simp)
    | cons i a =>
      have h : a.length ≤ p := Nat.le_of_succ_le_succ ha
      by_cases hp : a.length < p
      · simpa only [V, nextCost, if_pos hp] using nu (i::a) hp
      · simp only [V, nextCost, if_neg hp, List.take_of_length_le h]
        exact ((energyGradient I i).le_of_opNorm_le (energyGradient_norm_le I i) (z a)).trans
          (mul_le_mul_of_nonneg_left (size a h) (Real.sqrt_nonneg _))

end ThermalCrystals.Ground.ColdGain
