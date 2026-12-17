import ThermalCrystals.Ground.ShortMeasured

noncomputable section
set_option autoImplicit false
namespace ThermalCrystals.Ground.JOrigin

/-- The first Taylor derivative paired with degree d+1. -/
def oneBand (d : ℕ) (b : Fin (2*d+1)) (r : ℝ) (Φ : ModeValues) : ℂ :=
  ∑ j : Fin 3, ∑ i : Fin (2*(d+1)+1),
    ((r^2 * theoremJ_coupling d b (fun _ : Fin 1 => j) (d+1) i : ℝ) : ℂ) *
      Φ 1 (fun _ => j) (d+1) i

/-- At Taylor order one, the positive-power cutoff and the degree range
force the degree to be d+1, hence the radial power to be two. -/
theorem positive_split (d : ℕ) (b : Fin (2*d+1)) (r : ℝ) (Φ : ModeValues) :
    positiveModes d b r (d+8) Φ = oneBand d b r Φ +
      positiveModes d b r (d+8) (fun j ι e i => if j = 1 then 0 else Φ j ι e i) := by
  unfold positiveModes oneBand
  rw [← sub_eq_iff_eq_add, ← Finset.sum_sub_distrib, Finset.sum_eq_single 1]
  · simp only [ite_true, mul_zero, ite_self, Finset.sum_const_zero, sub_zero]
    rw [← (Equiv.funUnique (Fin 1) (Fin 3)).symm.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single (d+1)]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [ite_eq_left (show d+2 ≤ 1+(d+1) by omega), show 1+(d+1)-d = 2 by omega,
        Nat.factorial_one, Nat.cast_one, inv_one, one_mul, mul_comm _ (r^2)]
      rfl
    · intro e he hne
      rw [Finset.mem_range] at he
      exact Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)
    · intro h
      exact (h (Finset.mem_range.mpr (by omega))).elim
  · intro j _ hj
    simp only [ite_eq_right hj, sub_self]
  · intro h
    exact (h (Finset.mem_range.mpr (by omega))).elim

end ThermalCrystals.Ground.JOrigin
