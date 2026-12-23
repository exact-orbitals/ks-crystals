module

public import ThermalCrystals.DensityMatrixMajorization
public import ThermalCrystals.LatticeSums

/-! The number of electrons in a fibre is bounded by a constant plus the kinetic energy. -/

open MeasureTheory Filter Set Topology Complex InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace
@[expose] public noncomputable section
namespace ThermalCrystals.OperatorLayerMass
open DensityMatrix OperatorLayerMajorization

lemma modeOccupation_le_two (γ : DensityMatrix) (m : Fin 3 → ℤ) : γ.modeOccupation m ≤ 2 := by
  let e : Lp ℂ 2 μcell := (UnitAddTorus.mFourierBasis (d := Fin 3)) m
  have hr := congrArg Complex.re (γ.traceFunctional_rankOne e e)
  have hp := (γ.operator_pauli e).2
  have he : ‖e‖ = 1 := (UnitAddTorus.mFourierBasis (d := Fin 3)).orthonormal.norm_eq_one m
  change γ.modeOccupation m = (inner ℂ e (γ.operator e)).re at hr
  rw [hr]
  simpa only [he, one_pow, mul_one] using hp

/-- The trace is at most a constant plus the kinetic energy, uniformly over the Brillouin zone,
because finitely many plane waves have low energy and each is occupied at most twice. -/
theorem trace_le_kinetic (L : Lattice) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ κ ∈ BZ, ∀ γ : DensityMatrix, ∀ hT : γ.FiniteKinetic L κ,
      γ.trace ≤ A + γ.kineticEnergy L κ hT := by
  classical
  obtain ⟨C, hc⟩ := card_kin_le L
  refine ⟨max (2 * (C * (1 + 1 : ℝ) ^ (3 / 2 : ℝ))) 0, le_max_right _ _, ?_⟩
  intro κ hκ γ hT
  obtain ⟨hfin, hcard⟩ := hc κ hκ 1 (by norm_num)
  let S := hfin.toFinset
  have hSc : (S.card : ℝ) ≤ C * (1 + 1 : ℝ) ^ (3 / 2 : ℝ) := by
    simpa only [S, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin] using hcard
  have hs1 : Summable (fun m : Fin 3 → ℤ => if m ∈ S then (2 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := S) (fun m hm => ite_eq_right hm)
  have hs2 := kinetic_modes_summable γ L κ hT
  have hbound (m : Fin 3 → ℤ) : γ.modeOccupation m ≤
      (if m ∈ S then (2 : ℝ) else 0) + L.kin κ m * γ.modeOccupation m := by
    by_cases hm : m ∈ S
    · rw [ite_eq_left hm]
      exact (modeOccupation_le_two γ m).trans (le_add_of_nonneg_right
        (mul_nonneg (kin_nonneg L κ m) (γ.modeOccupation_nonneg m)))
    · rw [ite_eq_right hm, zero_add]
      have hkin : 1 ≤ L.kin κ m := by
        have hh : ¬ L.kin κ m ≤ 1 := by simpa only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hm
        exact (lt_of_not_ge hh).le
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hkin (γ.modeOccupation_nonneg m)
  have hb := (mode_trace_summable γ).tsum_le_tsum hbound (hs1.add hs2)
  rw [mode_trace, hs1.tsum_add hs2, ← kineticEnergy_eq_modes γ L κ hT] at hb
  have hsum : (∑' m : Fin 3 → ℤ, if m ∈ S then (2 : ℝ) else 0) = 2 * S.card := by
    rw [tsum_eq_sum (s := S) (fun m hm => ite_eq_right hm)]
    simp only [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, Finset.inter_self]
    ring
  rw [hsum] at hb
  exact hb.trans (add_le_add ((mul_le_mul_of_nonneg_left hSc (by norm_num : (0 : ℝ) ≤ 2)).trans
    (le_max_left _ 0)) (le_refl _))

end ThermalCrystals.OperatorLayerMass
