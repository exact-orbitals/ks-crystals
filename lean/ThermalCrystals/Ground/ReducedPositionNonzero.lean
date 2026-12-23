module

public import ThermalCrystals.Ground.FirstTagSourcePair
public import ThermalCrystals.Ground.NormingExteriorForm

/-! # A nonzero vector with reduced coordinates in `(−1, 1)` is not a lattice vector -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped Nat InnerProductSpace
namespace ThermalCrystals.Ground
open Interacting Transport

/-- A nonzero vector with reduced coordinates in `(−1, 1)` is not a lattice vector. -/
theorem reducePosition_ne_zero_of_coord_lt_one (S : Lattice) {w : Phys} (hw : w ≠ 0)
    (hc : ∀ j, |toCoord S w j| < 1) : reducePosition S w ≠ 0 := by
  intro h0
  apply hw
  have hz : toCoord S w = 0 := by
    funext j
    have hj := congrFun h0 j
    change ((toCoord S w j : ℝ) : UnitAddCircle) = 0 at hj
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hj
    have hb := hc j
    rw [← hk] at hb ⊢
    simp only [zsmul_eq_mul, mul_one] at hb ⊢
    have hk0 : k = 0 := by
      rw [abs_lt] at hb
      have h1 : (k : ℝ) < 1 := hb.2
      have h2 : (-1 : ℝ) < k := hb.1
      have : k < 1 := by exact_mod_cast h1
      have : -1 < k := by exact_mod_cast h2
      omega
    simp [hk0]
  have := fromCoord_toCoord S w
  rw [hz] at this
  rw [← this]
  unfold fromCoord
  simp

end ThermalCrystals.Ground
