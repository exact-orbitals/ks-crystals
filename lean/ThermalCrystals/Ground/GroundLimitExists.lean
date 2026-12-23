module

public import ThermalCrystals.StateMixture
public import ThermalCrystals.GibbsLimitExistence

/-!
# Existence of ground states and of their density limits

The energies of the eigenstates of a supercell have a minimum, because the partition sum converges.
The densities of the ground states have a common mass, so a subsequence of them converges. -/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ThermalCrystals.Ground

open Interacting

variable {Λ : Lattice}

private theorem exists_minimal_level {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (cell : GibbsCell M 1 l hl) : ∃ n, ∀ m, cell.levels.energy n ≤ cell.levels.energy m := by
  let A := {n | cell.levels.energy n ≤ cell.levels.energy 0}
  have hp : ENNReal.ofReal (Real.exp (-cell.levels.β * cell.levels.energy 0)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hfin : A.Finite :=
    (ENNReal.finite_const_le_of_tsum_ne_top cell.levels.summable.tsum_ofReal_ne_top hp).subset
      (fun n hn => by
        change ENNReal.ofReal (Real.exp (-cell.levels.β * cell.levels.energy 0)) ≤
          ENNReal.ofReal (Real.exp (-cell.levels.β * cell.levels.energy n))
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        have hβ := cell.levels.beta_pos
        change cell.levels.energy n ≤ cell.levels.energy 0 at hn
        nlinarith)
  obtain ⟨n, hn, hmin⟩ := Set.exists_min_image A cell.levels.energy hfin
    ⟨0, show cell.levels.energy 0 ≤ cell.levels.energy 0 from le_rfl⟩
  refine ⟨n, fun m => ?_⟩
  by_cases hm : cell.levels.energy m ≤ cell.levels.energy 0
  · exact hmin m hm
  · exact hn.trans (le_of_not_ge hm)

/-- Every supercell has a ground state. -/
theorem GroundMixture.nonempty (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) :
    Nonempty (GroundMixture M l hl) := by
  obtain ⟨cell, hcell⟩ := GibbsNonvacuity.exists_gibbsCell M l hl zero_lt_one .full
  obtain ⟨n₀, hn₀⟩ := exists_minimal_level cell
  exact ⟨{
    cell with
    weight := fun n => if n = n₀ then 1 else 0
    weight_nonneg := fun n => by split_ifs <;> norm_num
    weight_sum := hasSum_ite_eq n₀ 1
    unrestricted := hcell
    ground := fun n hn => by
      obtain rfl : n = n₀ := by_contra fun h => hn (ite_eq_right h)
      exact hn₀ }⟩

/-- Every neutral crystal has a density limit of ground states. -/
theorem exists_groundLimit (M : NeutralMotif Λ) :
    ∃ ν : Measure Cell, IsGroundLimit M ν := by
  let E (j : ℕ) := (GroundMixture.nonempty M (j + 1) (Nat.le_add_left 1 j)).some
  obtain ⟨φ, ν, hν, hφ, -, weak⟩ := measure_tendsto_subseq (fun j => (E j).primitiveMeasure)
    (Nat.cast_pos.mpr M.q_pos) fun j => (E j).mass.trans (ENNReal.ofReal_natCast _).symm
  exact ⟨ν, hν, fun j => φ j + 1, fun j => Nat.le_add_left 1 (φ j), fun j => E (φ j),
    (hφ.add_const 1).tendsto_atTop, weak⟩

end ThermalCrystals.Ground
