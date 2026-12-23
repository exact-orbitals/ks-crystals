module

public import ThermalCrystals.Ground.TwoHoleEwaldShift
public import ThermalCrystals.CoulombPairForm

/-! # Uniform motif charge at a physical observation centre -/

@[expose] public noncomputable section
namespace ThermalCrystals.Ground
open Interacting

/-- Every reduced centre meets at most one copy of each primitive motif site, at every
positive supercell size. In particular a pole charge costs at most the primitive total. -/
theorem twoHoleSiteCharge_le_q {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    (c : Cell) : twoHoleSiteCharge M l hl c ≤ (M.q : ℝ) := by
  classical
  let := M.fintypeSite
  rw [twoHoleSiteCharge, M.charge_sum, Finset.sum_comm]
  apply Finset.sum_le_sum
  intro s _
  by_cases hit : ∃ j, nucleusCell M l hl j s = c
  · obtain ⟨j, hj⟩ := hit
    rw [Finset.sum_eq_single j, ite_eq_left hj]
    · intro k _ hkj
      apply ite_eq_right
      intro hk
      have eq : (k, s) = (j, s) := supercellNuclei_injective M l hl (hk.trans hj.symm)
      exact hkj (congrArg Prod.fst eq)
    · simp
  · have miss (j : Fin 3 → Fin l) : nucleusCell M l hl j s ≠ c := fun eq => hit ⟨j,eq⟩
    simp only [ite_eq_right (miss _), Finset.sum_const_zero]
    exact (M.charge_pos s).le

end ThermalCrystals.Ground
