import ThermalCrystals.Ground.OneHoleJetLiftLocalFiveEnergy

/-! # Ordered cutoffs on the original chart

All constants come from the fixed smooth cutoff, including derivatives
of its Laplacian. The collar can be inside any prescribed open ball.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity ColumnEngine
attribute [local instance] InnerProductSpace.complexToReal

namespace LiftRegularity

/-- Bounds on all ordered derivatives of a cutoff through order `k`. -/
def OneHoleLocalCap {n : ℕ} : ℕ → Cutoff n → ℝ → Prop
  | 0, φ, D => ∀ x, |φ x| ≤ D
  | k+1, φ, D => (∀ x, |φ x| ≤ D) ∧ ∀ i, OneHoleLocalCap k (cutDeriv i φ) D

variable {n k : ℕ} {φ : Cutoff n} {D B : ℝ}

theorem oneHole_cap_zero (h : OneHoleLocalCap k φ D) : ∀ x, |φ x| ≤ D := by
  cases k with
  | zero => exact h
  | succ k => rw [OneHoleLocalCap] at h; exact h.1

theorem oneHole_cap_down (h : OneHoleLocalCap (k+1) φ D) : OneHoleLocalCap k φ D := by
  induction k generalizing φ with
  | zero => exact oneHole_cap_zero h
  | succ k ih =>
    rw [OneHoleLocalCap] at h ⊢
    exact ⟨h.1,fun i => ih (h.2 i)⟩

theorem oneHole_cap_up (h : OneHoleLocalCap k φ D) (le : D ≤ B) : OneHoleLocalCap k φ B := by
  induction k generalizing φ with
  | zero => exact fun x => (oneHole_cap_zero h x).trans le
  | succ k ih =>
    rw [OneHoleLocalCap] at h ⊢
    exact ⟨fun x => (h.1 x).trans le,fun i => ih (h.2 i)⟩

theorem oneHole_local_cap (k : ℕ) (φ : Cutoff n) :
    ∃ D : ℝ, 0 ≤ D ∧ OneHoleLocalCap k φ D := by
  induction k generalizing φ with
  | zero =>
    obtain ⟨D,c⟩ := oneHole_regular_cut_exists φ
    exact ⟨D,(abs_nonneg _).trans (c.cap.1 0),c.cap.1⟩
  | succ k ih =>
    choose b _hb q using fun i => ih (cutDeriv i φ)
    obtain ⟨U,hU⟩ := (Set.finite_range b).bddAbove
    obtain ⟨D,c⟩ := oneHole_regular_cut_exists φ
    refine ⟨max D U,((abs_nonneg _).trans (c.cap.1 0)).trans (le_max_left _ _),?_⟩
    rw [OneHoleLocalCap]
    exact ⟨fun x => (c.cap.1 x).trans (le_max_left _ _),fun i =>
      oneHole_cap_up (q i) ((hU ⟨i,rfl⟩).trans (le_max_right _ _))⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {v : Column n H}

theorem oneHole_local_order_cut (cap : OneHoleLocalCap k φ D) (o : OneHoleModeOrder k v B) :
    OneHoleModeOrder k (cutColumn φ v) (2^k*(D*B)) := by
  have hD := (abs_nonneg _).trans (oneHole_cap_zero cap 0)
  have hB := (norm_nonneg _).trans (oneHole_order_mass o)
  induction k generalizing v φ with
  | zero =>
    rw [pow_zero,one_mul]
    exact oneHole_cut_le φ v (oneHole_cap_zero cap) (oneHole_order_mass o)
  | succ k ih =>
    have lower := oneHole_cap_down cap
    have base := oneHole_order_down o
    rw [OneHoleLocalCap] at cap
    rw [OneHoleModeOrder] at o ⊢
    obtain ⟨m,g,w,p⟩ := o
    refine ⟨(oneHole_cut_le φ v cap.1 m).trans (le_mul_of_one_le_left (mul_nonneg hD hB)
      (one_le_pow₀ (by norm_num))),fun i => cutColumn (cutDeriv i φ) v + cutColumn φ (g i),
      cutColumn_gradient φ v g w,?_⟩
    intro i
    rw [show (2:ℝ)^(k+1)*(D*B) = 2^k*(D*B)+2^k*(D*B) by ring]
    exact oneHole_order_plus (ih (cap.2 i) base) (ih lower (p i))

end LiftRegularity
end ThermalCrystals.Ground
