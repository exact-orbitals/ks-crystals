import ThermalCrystals.Ground.LiftSignedRoot
import ThermalCrystals.Ground.LiftPhysicalDerivativeRows
import ThermalCrystals.Ground.LiftRowBounds

/-! # Ordered form rows of a signed equation

The measured kinetic jet identifies every lifted derivative. Only its
value enters the budget. At a positive word the ordinary source loses
its first letter while the flux and the loss keep the whole word.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped InnerProductSpace

namespace ThermalCrystals.Ground.LiftRegularity

variable {n p : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "Word" => List (Fin n)

def signedGraphCost (g s : Word → ℝ) (b : ℝ) (l : Word → ℝ) : Word → ℝ
  | [] => s [] + Real.sqrt (g [] * b + l [] ^ 2)
  | i :: a => Real.sqrt 2 * g a + s (i :: a) + l (i :: a)

/-- Retain the measured rows together with an energy witness at each
word. Its gradient gives one more ambient derivative. Its transverse
component gives a form row at the current order. -/
theorem signedEnergyRows (J : F →L[ℝ] H)
    (A : F →L[ℝ] F) (P N : H →L[ℝ] H)
    (cmp : J.comp A = P.comp J) (sym : P.toLinearMap.IsSymmetric)
    (ims : ∀ v, ‖A v‖^2 ≤ inner ℝ v (A (A v)) + ‖N (J v)‖^2)
    (w : energyGraph n J) (G : Column n H) (S : Column n F)
    (law : M1ReceiverEquation J A P cmp w G S)
    {g s u l : Word → ℝ}
    (hg : TopZeroHasRows p G g) (hs : TopZeroHasRows (p+1) S s)
    (hu : TopZeroHasRows (p+1) (P.compLpL 2 volume (energyValue J w)) u)
    (hl : TopZeroHasRows (p+1) (N.compLpL 2 volume (energyValue J w)) l) :
    ∃ z : Word → energyGraph n J,
      z [] = transverseMask J A P cmp w ∧
      (∀ a, a.length < p+1 → HasHilbertWeakGradientN (energyValue J (z a))
        (fun i => energyValue J (z (i::a)))) ∧
      (∀ a, a.length ≤ p+1 → ‖energyValue J (z a)‖ ≤ u a) ∧
      ∀ a, a.length ≤ p+1 → ‖z a‖ ≤ signedGraphCost g s (u []) l a := by
  obtain ⟨R, er, dr, nr⟩ := hg
  obtain ⟨T, et, dt, nt⟩ := hs
  obtain ⟨U, eu, du, nu⟩ := hu
  obtain ⟨L, el, dl, nl⟩ := hl
  have step (i : Fin n) (a : Word) (h : a.length ≤ p) :
      ∃ z : energyGraph n J, energyValue J z = U (i::a) ∧
        ‖z‖ ≤ signedGraphCost g s (u []) l (i::a) := by
    obtain ⟨z, ez, nz⟩ := m1_receiver_ordered_gain J A P N cmp sym ims w a i R U L T
      (by rw [er, et]; exact law) eu el (fun b hb => dr b (hb.trans_le h))
      (fun b hb => du b (Nat.lt_succ_of_le (hb.trans h)))
      (fun b hb => dl b (Nat.lt_succ_of_le (hb.trans h)))
      (fun b hb => dt b (Nat.lt_succ_of_le (hb.trans h)))
    have ha : (i::a).length ≤ p+1 := Nat.succ_le_succ h
    exact ⟨z, ez, nz.trans (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (nr a h) (Real.sqrt_nonneg _)) (nt _ ha)) (nl _ ha))⟩
  choose! dz hit bound using step
  let z : Word → energyGraph n J
    | [] => transverseMask J A P cmp w
    | i :: a => dz i a
  have read (a : Word) (ha : a.length ≤ p+1) : energyValue J (z a) = U a := by
    cases a with
    | nil => exact (transverseMask_value J A P cmp w).trans eu.symm
    | cons i a => exact hit i a (Nat.le_of_succ_le_succ ha)
  refine ⟨z, rfl, ?_, ?_, ?_⟩
  · intro a ha
    have axes (i : Fin n) := read (i::a) (Nat.succ_le_of_lt ha)
    simp only [read a ha.le, axes]
    exact du a ha
  · exact fun a ha => (congrArg norm (read a ha)).trans_le (nu a ha)
  intro a ha
  cases a with
  | nil =>
    exact m1_receiver_root_gain J A P N cmp sym ims w G S law
      (g := g []) (s := s []) (u := u []) (l := l [])
      (by rw [← er]; exact nr [] (by simp)) (by rw [← et]; exact nt [] ha)
      (by rw [← eu]; exact nu [] ha) (by rw [← el]; exact nl [] ha)
  | cons i a => exact bound i a (Nat.le_of_succ_le_succ ha)

/-- Injectivity identifies the transverse components of one chosen
family of energy lifts as successive derivatives of its root. -/
theorem transverseRows (J : F →L[ℝ] H) (inj : Function.Injective J)
    (z : Word → energyGraph n J) {c : Word → ℝ}
    (du : ∀ a, a.length < p+1 → HasHilbertWeakGradientN (energyValue J (z a))
      (fun i => energyValue J (z (i::a))))
    (bound : ∀ a, a.length ≤ p+1 → ‖z a‖ ≤ c a) :
    TopZeroHasRows (p+1) (energyTransverse J (z [])) c := by
  let f := fun b => energyTransverse J (z b)
  refine ⟨f, rfl, ?_,
    fun b h => (show ‖f b‖ ≤ ‖z b‖ from WithLp.norm_fst_le _ (z b).val).trans (bound b h)⟩
  intro b hb
  refine weakGradient_of_injective_fiber J inj (f b) (fun i => f (i::b)) ?_
  exact du b hb

end ThermalCrystals.Ground.LiftRegularity
