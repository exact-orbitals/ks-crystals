module

public import ThermalCrystals.Ground.OneHoleJetLiftLocalTailRotation
public import ThermalCrystals.Ground.OneHoleJetLiftLocalTailDescent
public import ThermalCrystals.Ground.LiftDriftSource

/-! Iterated angular descent and Hardy inequalities bound inverse-radius powers of a column in the
high angular tail. -/

@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnRegularity ContinuousLinearMap
attribute [local instance] InnerProductSpace.complexToReal

/-- Recursive uniform inverse-radius norm bound for high angular columns. -/
def oneHoleHighPoleBound (B : ℝ) : ℕ → ℝ
  | 0 => B
  | p+1 => max (oneHoleHighPoleBound B p)
      (max (oneHoleHardyBound 1 B) (Real.sqrt (3 * (oneHoleHighPoleBound B p)^2)))

private theorem cost_mono (B : ℝ) : Monotone (oneHoleHighPoleBound B) :=
  monotone_nat_of_le_succ fun n => by
    rw [oneHoleHighPoleBound.eq_2]
    exact le_max_left _ _

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
private theorem pole_raise {p : ℕ} {u : Column 3 H} {B T : ℝ}
    (a : OneHoleLocalPole p u B) (le : B ≤ T) : OneHoleLocalPole p u T := by
  obtain ⟨v,b,r⟩ := a
  exact ⟨v,b.trans le,r⟩

/-- High at level k means the projection below degree k is zero.
The last allowed power is k+1. -/
theorem oneHole_tail_pole_order (p k : ℕ) (le : p ≤ k+1) (u : Column 3 H)
    (high : angularTail k u = u) {B : ℝ} (top : OneHoleModeOrder p u B) :
    OneHoleLocalPole p u (oneHoleHighPoleBound B p) := by
  induction p generalizing u k with
  | zero => exact ⟨u,oneHole_order_mass top,by simp⟩
  | succ p ih =>
    rw [oneHoleHighPoleBound.eq_2]
    by_cases hp : p = 0
    · subst p
      exact pole_raise (localPole_one top) ((le_max_left _ _).trans (le_max_right _ _))
    cases k with
    | zero => omega
    | succ k =>
      have lower := ih (k+1) (by omega) u high (oneHole_order_down top)
      rw [OneHoleModeOrder] at top
      obtain ⟨_,g,weak,bd⟩ := top
      have grad (i) := ih k (by omega) (g i) (oneHole_tail_derivative k u g weak high i) (bd i)
      exact pole_raise (oneHole_tail_pole_step (by omega : 0 < k+1) u g weak high lower grad)
        ((le_max_right _ _).trans (le_max_right _ _))

omit [TopologicalSpace.SeparableSpace H] in
theorem oneHole_tail_fixed (k : ℕ) (u : Column 3 H) :
    angularTail k (angularTail k u) = angularTail k u := by
  let v := angularTail k u
  have zero : ∑ d ∈ Finset.range k, angularProj d v = 0 :=
    Finset.sum_eq_zero fun d h => (angularProj_angularTail d k u).trans (ite_eq_left (Finset.mem_range.mp h))
  change angularTail k v = v
  simp only [angularTail,sub_apply,one_apply_eq_self,
    sum_apply,zero,sub_zero]

/-- Ordered derivatives retain the angular threshold needed to control the remaining inverse-radius
powers with a single constant. -/
theorem oneHole_tail_inverse_radius_bounds {s k : ℕ} (le : s ≤ k+1) {J : List (Fin 3) → Phys → H}
    (jet : IsHilbertSobolevJet s J) (high : angularTail k (jetColumn (J [])) = jetColumn (J []))
    {B : ℝ} (bd : ∀ w : List (Fin 3), w.length ≤ s → ‖jetColumn (J w)‖ ≤ B)
    (p : ℕ) (w : List (Fin 3)) (len : p + w.length ≤ s) :
    OneHoleLocalPole p (jetColumn (J w)) (oneHoleHighPoleBound B s) := by
  have desc (v : List (Fin 3)) (hv : v.length ≤ s) :
      angularTail (k-v.length) (jetColumn (J v)) = jetColumn (J v) := by
    induction v with
    | nil => exact high
    | cons i v ih =>
      rw [List.length_cons] at hv ⊢
      by_cases h : v.length < k
      · have prev := ih (by omega)
        rw [show k-v.length = (k-(v.length+1))+1 by omega] at prev
        exact oneHole_tail_derivative _ _ (fun j => jetColumn (J (j::v)))
          (jetColumn_gradient jet v (by omega)) prev i
      · rw [show k-(v.length+1) = 0 by omega]
        simp [angularTail]
  exact pole_raise (oneHole_tail_pole_order p (k-w.length) (by omega) _ (desc w (by omega))
    (oneHole_order_of_jet jet bd p w len)) (cost_mono B (by omega))

end ThermalCrystals.Ground.LiftRegularity
