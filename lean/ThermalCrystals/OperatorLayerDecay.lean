import ThermalCrystals.OperatorLayerMajorization
import ThermalCrystals.OperatorLayerOrder

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
noncomputable section
namespace ThermalCrystals.OperatorLayerDecay
open DensityMatrix OperatorLayerMajorization OperatorLayerOrder

/-- Counting growth plus a bounded weighted occupation sum gives the dimension-three
occupation exponent 5/3. All assumptions are scalar and the cost is at least one. -/
theorem decay_of_count_bound {n a : ℕ → ℝ} (hn0 : ∀ i, 0 ≤ n i) (hn : Antitone n)
    (ha : Monotone a) (ha1 : ∀ i, 1 ≤ a i) (hs : Summable (fun i => a i * n i))
    {H C : ℝ} (hH : (∑' i, a i * n i) ≤ H) (hC : 0 < C)
    (hc : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) ≤ C * (a k) ^ (3 / 2 : ℝ)) (j : ℕ) :
    n j * ((j + 1 : ℕ) : ℝ) ^ (5 / 3 : ℝ) ≤ 2 * (2 * C) ^ (2 / 3 : ℝ) * H := by
  let k : ℕ := j / 2
  let m : ℕ := j + 1
  have hm : (0 : ℝ) < m := by dsimp [m]; positivity
  have ha0 (i : ℕ) : 0 ≤ a i := (by norm_num : (0 : ℝ) ≤ 1).trans (ha1 i)
  have hmc : (m : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) := by
    have hh : m ≤ 2 * (k + 1) := by dsimp [m, k]; omega
    exact_mod_cast hh
  have hmb : (m : ℝ) ≤ 2 * C * (a k) ^ (3 / 2 : ℝ) := by nlinarith [hc k]
  have hp : (m : ℝ) ^ (2 / 3 : ℝ) ≤ (2 * C) ^ (2 / 3 : ℝ) * a k := by
    have hh := Real.rpow_le_rpow hm.le hmb (by norm_num : (0 : ℝ) ≤ 2 / 3)
    have he : (2 * C * (a k) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) =
        (2 * C) ^ (2 / 3 : ℝ) * a k := by
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (ha0 k) _), ← Real.rpow_mul (ha0 k)]
      norm_num
    exact hh.trans_eq he
  have hcard : (m : ℝ) / 2 ≤ ((j + 1 - k : ℕ) : ℝ) := by
    have hh : m ≤ 2 * (j + 1 - k) := by dsimp [m, k]; omega
    have hr : (m : ℝ) ≤ 2 * ((j + 1 - k : ℕ) : ℝ) := by exact_mod_cast hh
    linarith
  have hS : n j * a k * ((j + 1 - k : ℕ) : ℝ) ≤ H := by
    calc
      _ = ∑ _i ∈ Finset.Icc k j, a k * n j := by simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; ring
      _ ≤ ∑ i ∈ Finset.Icc k j, a i * n i := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := Finset.mem_Icc.mp hi
        exact (mul_le_mul_of_nonneg_right (ha hi'.1) (hn0 j)).trans
          (mul_le_mul_of_nonneg_left (hn hi'.2) (ha0 i))
      _ ≤ ∑' i, a i * n i := hs.sum_le_tsum _ (fun i _ => mul_nonneg (ha0 i) (hn0 i))
      _ ≤ H := hH
  have hhalf : n j * (m : ℝ) / 2 * a k ≤ H := by
    have hh := mul_le_mul_of_nonneg_left hcard (mul_nonneg (hn0 j) (ha0 k))
    nlinarith
  have hmPow : (m : ℝ) * (m : ℝ) ^ (2 / 3 : ℝ) = (m : ℝ) ^ (5 / 3 : ℝ) := by
    rw [show (5 / 3 : ℝ) = 1 + 2 / 3 by norm_num, Real.rpow_add hm, Real.rpow_one]
  have hnmm := mul_le_mul_of_nonneg_left hp (mul_nonneg (hn0 j) hm.le)
  change n j * (m : ℝ) ^ (5 / 3 : ℝ) ≤ _
  calc
    _ = n j * (m : ℝ) * (m : ℝ) ^ (2 / 3 : ℝ) := by rw [← hmPow]; ring
    _ ≤ n j * (m : ℝ) * ((2 * C) ^ (2 / 3 : ℝ) * a k) := hnmm
    _ = (2 * (2 * C) ^ (2 / 3 : ℝ)) * (n j * (m : ℝ) / 2 * a k) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hhalf (by positivity)

/-- A1 occupation decay for decreasing spectral occupations. The constant is uniform
in the fibre over the zone; only the finite trace plus kinetic energy occurs on the right. -/
theorem occupation_decay_mul (L : Lattice) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ κ ∈ BZ, ∀ γ : DensityMatrix, ∀ hT : γ.FiniteKinetic L κ, Antitone γ.n →
      ∀ j : ℕ, γ.n j * ((j + 1 : ℕ) : ℝ) ^ (5 / 3 : ℝ) ≤
        C * (γ.trace + γ.kineticEnergy L κ hT) := by
  obtain ⟨C, hC, hc⟩ := ordered_mode_count L
  refine ⟨2 * (2 * C) ^ (2 / 3 : ℝ), by positivity, ?_⟩
  intro κ hκ γ hT hn j
  obtain ⟨e, he⟩ := exists_monotone_kin_equiv L hκ
  obtain ⟨hkS, hkB⟩ := kyFan_bound γ L κ hT hn e he
  have hs : Summable (fun i => (1 + L.kin κ (e i)) * γ.n i) := by
    simpa only [add_mul, one_mul] using γ.trace_summable.add hkS
  have hH : (∑' i, (1 + L.kin κ (e i)) * γ.n i) ≤ γ.trace + γ.kineticEnergy L κ hT := by
    simp only [add_mul, one_mul]
    rw [γ.trace_summable.tsum_add hkS]
    change (∑' i, γ.n i) + (∑' i, L.kin κ (e i) * γ.n i) ≤
      (∑' i, γ.n i) + γ.kineticEnergy L κ hT
    exact add_le_add (le_refl (∑' i, γ.n i)) hkB
  apply decay_of_count_bound (n := γ.n) (a := fun i => 1 + L.kin κ (e i))
    (H := γ.trace + γ.kineticEnergy L κ hT) (C := C) γ.occ_nonneg hn (fun i j hij => add_le_add (le_refl 1) (he hij))
    (fun i => le_add_of_nonneg_right (kin_nonneg L κ (e i))) hs hH hC (hc κ hκ e he) j

/-- The conventional inverse-power form, indexed by j+1 so that j=0 is included. -/
theorem occupation_decay (L : Lattice) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ κ ∈ BZ, ∀ γ : DensityMatrix, ∀ hT : γ.FiniteKinetic L κ, Antitone γ.n →
      ∀ j : ℕ, γ.n j ≤ C * (γ.trace + γ.kineticEnergy L κ hT) *
        ((j + 1 : ℕ) : ℝ) ^ (-(5 / 3 : ℝ)) := by
  obtain ⟨C, hC, hc⟩ := occupation_decay_mul L
  refine ⟨C, hC, fun κ hκ γ hT hn j => ?_⟩
  have hm : (0 : ℝ) < (j + 1 : ℕ) := by positivity
  have hb := (le_div_iff₀ (Real.rpow_pos_of_pos hm (5 / 3 : ℝ))).2 (hc κ hκ γ hT hn j)
  simpa only [div_eq_mul_inv, Real.rpow_neg hm.le] using hb

end ThermalCrystals.OperatorLayerDecay
