module

public import ThermalCrystals.Ground.LiftDriftSource
public import ThermalCrystals.Ground.OneHoleJetLiftPoleStep

/-! # Bounded ordered derivatives and inverse powers of the radius

`OneHoleModeOrder s u B` bounds every ordered weak derivative of `u` through order `s` by `B`,
and `OneHoleLocalPole k u B` bounds the column `|x|⁻ᵏ u` by `B`. Hardy's inequality gives the
first inverse power from one derivative. -/

@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity

section Order

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- All ordered weak derivatives, including the empty derivative, have L² norm at most B. -/
def OneHoleModeOrder : ℕ → Column n H → ℝ → Prop
  | 0, f, B => ‖f‖ ≤ B
  | s+1, f, B => ‖f‖ ≤ B ∧ ∃ g : Fin n → Column n H,
      HasHilbertWeakGradientN f (fun i => g i) ∧ ∀ i, OneHoleModeOrder s (g i) B

omit [CompleteSpace H] in
theorem oneHole_order_of_jet {p : ℕ} {J : List (Fin n) → Euclid n → H}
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

omit [CompleteSpace H] in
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

omit [CompleteSpace H] in
theorem oneHole_order_mass (o : OneHoleModeOrder s u B) : ‖u‖ ≤ B := by
  cases s with
  | zero => exact o
  | succ s => rw [OneHoleModeOrder] at o; exact o.1

end Order

attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
variable {B : ℝ} {u : Column 3 H}

/-- The column `|x|⁻ᵏ u` is square integrable with norm at most `B`. -/
def OneHoleLocalPole (k : ℕ) (u : Column 3 H) (B : ℝ) : Prop :=
  ∃ y : Column 3 H, ‖y‖ ≤ B ∧ ∀ᵐ x ∂volume, y x = (‖x‖⁻¹ ^ k) • u x

theorem localPole_one (o : OneHoleModeOrder 1 u B) :
    OneHoleLocalPole 1 u (oneHoleHardyBound 1 B) := by
  rw [OneHoleModeOrder] at o
  refine ⟨_,oneHole_primary_hardy 1 u o.2,?_⟩
  obtain ⟨_,g,w,_⟩ := o
  filter_upwards [parentPrimaryPole_ae 1 u g w] with x h
  rw [h,one_smul,pow_one]

end ThermalCrystals.Ground.LiftRegularity
