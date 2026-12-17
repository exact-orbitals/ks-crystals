import ThermalCrystals.Ground.OneHoleJetLiftModeOrder
import ThermalCrystals.Ground.LiftPhysicalDriftSource
import ThermalCrystals.Ground.LiftTransverseMask
import ThermalCrystals.Ground.OneHoleJetLiftWeakColumns

/-! # Cartesian order estimates for the physical trace and linear products -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open private gradient_add gradient_smul gradient_sum jetColumn_gradient from
  ThermalCrystals.Ground.LiftPhysicalDriftSource

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem oneHole_order_of_jet {p : ℕ} {J : List (Fin n) → Space n → H}
    (jet : IsHilbertSobolevJet p J) {B : ℝ}
    (bound : ∀ w : List (Fin n), w.length ≤ p → ‖jetColumn (J w)‖ ≤ B)
    (s : ℕ) (w : List (Fin n)) (le : s + w.length ≤ p) :
    OneHoleModeOrder s (jetColumn (J w)) B := by
  induction s generalizing w with
  | zero => exact bound w (by omega)
  | succ s ih =>
    rw [OneHoleModeOrder]
    refine ⟨bound w (by omega),fun i => jetColumn (J (i::w)),
      jetColumn_gradient jet w (by omega),fun i => ih _ ?_⟩
    rw [List.length_cons]
    omega

variable {s : ℕ} {u v : Column n H} {B C : ℝ}

theorem oneHole_order_down (h : OneHoleModeOrder (s+1) u B) :
    OneHoleModeOrder s u B := by
  induction s generalizing u with
  | zero =>
    rw [OneHoleModeOrder] at h
    exact h.1
  | succ s ih =>
    rw [OneHoleModeOrder] at h ⊢
    obtain ⟨b,g,w,d⟩ := h
    exact ⟨b,g,w,fun i => ih (d i)⟩

theorem oneHole_order_plus (h : OneHoleModeOrder s u B) (k : OneHoleModeOrder s v C) :
    OneHoleModeOrder s (u+v) (B+C) := by
  induction s generalizing u v with
  | zero => exact (norm_add_le u v).trans (add_le_add h k)
  | succ s ih =>
    rw [OneHoleModeOrder] at h k ⊢
    obtain ⟨b,g,w,d⟩ := h
    obtain ⟨c,f,z,e⟩ := k
    exact ⟨(norm_add_le u v).trans (add_le_add b c),fun i => g i + f i,
      gradient_add w z,fun i => ih (d i) (e i)⟩

theorem oneHole_order_scale (h : OneHoleModeOrder s u B) (t : ℝ) :
    OneHoleModeOrder s (t • u) (|t| * B) := by
  have bound (p : Column n H) (hp : ‖p‖ ≤ B) : ‖t • p‖ ≤ |t| * B := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hp (abs_nonneg _)
  induction s generalizing u with
  | zero => exact bound u h
  | succ s ih =>
    rw [OneHoleModeOrder] at h ⊢
    obtain ⟨b,g,w,d⟩ := h
    exact ⟨bound u b,fun i => t • g i,gradient_smul t w,fun i => ih (d i)⟩

theorem oneHole_order_fibre (h : OneHoleModeOrder s u B) (L : H →L[ℝ] H)
    (cap : ∀ y, ‖L y‖ ≤ C * ‖y‖) (hc : 0 ≤ C) :
    OneHoleModeOrder s (L.compLpL 2 volume u) (C * B) := by
  have bound (p : Column n H) (hp : ‖p‖ ≤ B) : ‖L.compLpL 2 volume p‖ ≤ C * B := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hp hc)
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [L.coeFn_compLpL p] with x e
    rw [e]
    exact cap _
  induction s generalizing u with
  | zero => exact bound u h
  | succ s ih =>
    rw [OneHoleModeOrder] at h ⊢
    obtain ⟨b,g,w,d⟩ := h
    exact ⟨bound u b,fun i => L.compLpL 2 volume (g i),weakGradient_fiber L u g w,
      fun i => ih (d i)⟩

theorem oneHole_order_mass (o : OneHoleModeOrder s u B) : ‖u‖ ≤ B := by
  cases s with
  | zero => exact o
  | succ s => rw [OneHoleModeOrder] at o; exact o.1

theorem oneHole_order_mono (h : OneHoleModeOrder s u B) (le : B ≤ C) : OneHoleModeOrder s u C := by
  induction s generalizing u with
  | zero => exact (oneHole_order_mass h).trans le
  | succ s ih =>
    rw [OneHoleModeOrder] at h ⊢
    obtain ⟨e,g,w,q⟩ := h
    exact ⟨e.trans le,g,w,fun i => ih (q i)⟩

/-- A difference quotient along a coordinate costs one order and keeps the bound. -/
theorem oneHole_order_step (o : OneHoleModeOrder (s+1) u B) (j : Fin n) (t : ℝ) :
    OneHoleModeOrder s (difference (EuclideanSpace.single j 1) t u) B := by
  induction s generalizing u with
  | zero =>
    rw [OneHoleModeOrder] at o
    obtain ⟨_,g,w,d⟩ := o
    exact (difference_norm_le _ _ w j t).trans (oneHole_order_mass (d j))
  | succ s ih =>
    rw [OneHoleModeOrder] at o ⊢
    obtain ⟨_,g,w,d⟩ := o
    exact ⟨(difference_norm_le _ _ w j t).trans (oneHole_order_mass (d j)),
      fun i => difference (EuclideanSpace.single j 1) t (g i),
      oneHole_difference_weak u g w _ _,fun i => ih (d i)⟩

theorem oneHole_order_sum {m : ℕ} (f : Fin m → Column n H) (paid : ∀ i, OneHoleModeOrder s (f i) B) :
    OneHoleModeOrder s (∑ i, f i) ((m:ℝ)*B) := by
  have bound (p : Fin m → Column n H) (hp : ∀ i, ‖p i‖ ≤ B) : ‖∑ i, p i‖ ≤ (m:ℝ)*B := by
    refine (norm_sum_le _ _).trans ?_
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hp j)
  induction s generalizing f with
  | zero => exact bound f paid
  | succ s ih =>
    have rows (i : Fin m) : ‖f i‖ ≤ B ∧ ∃ g : Fin n → Column n H,
        HasHilbertWeakGradientN (f i) (fun j => g j) ∧ ∀ j, OneHoleModeOrder s (g j) B := by
      exact paid i
    choose g weak sub using fun i => (rows i).2
    rw [OneHoleModeOrder]
    exact ⟨bound f (fun i => (rows i).1),fun j => ∑ i, g i j,
      gradient_sum Finset.univ f g (fun i _ => weak i),fun j => ih _ (fun i => sub i j)⟩

theorem oneHole_order_sum_three (f : Fin 3 → Column n H)
    (paid : ∀ i, OneHoleModeOrder s (f i) B) :
    OneHoleModeOrder s (∑ i, f i) (3*B) := by
  simpa only [Nat.cast_ofNat] using oneHole_order_sum f paid

end ThermalCrystals.Ground.LiftRegularity
