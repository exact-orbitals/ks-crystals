module

public import ThermalCrystals.FreeElectrons

/-! The partition of the Brillouin zone into the half-open cubes based at the points of a uniform
grid. -/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace ThermalCrystals

/-- The half-open cube of side `1/G` whose smallest corner is the grid point `j / G`. -/
def gridCube (G : ℕ) (j : Fin 3 → Fin G) : Set (Fin 3 → ℝ) :=
  Set.pi Set.univ fun i => Set.Ico (gridPoint G j i) ((((j i : ℕ) : ℝ) + 1) / G)

lemma measurableSet_gridCube (G : ℕ) (j : Fin 3 → Fin G) : MeasurableSet (gridCube G j) := by
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ico

lemma gridCube_subset_BZ {G : ℕ} (hG : 0 < G) (j : Fin 3 → Fin G) : gridCube G j ⊆ BZ := by
  intro κ hκ i _
  have hG0 : (0 : ℝ) < G := by exact_mod_cast hG
  have hκi := hκ i (Set.mem_univ i)
  refine ⟨hκi.1.trans' ?_, hκi.2.trans_le ?_⟩
  · exact (gridPoint_mem_BZ hG j i (Set.mem_univ i)).1
  · rw [div_le_one hG0]
    exact_mod_cast (j i).isLt

lemma iUnion_gridCube {G : ℕ} (hG : 0 < G) : ⋃ j, gridCube G j = BZ := by
  apply Set.Subset.antisymm
  · exact Set.iUnion_subset fun j => gridCube_subset_BZ hG j
  · intro κ hκ
    have hG0 : (0 : ℝ) < G := by exact_mod_cast hG
    have hcoord : ∀ i, ∃ n < G, κ i ∈ Set.Ico ((n : ℝ) / G) (((n : ℝ) + 1) / G) := by
      intro i
      have hmem : κ i ∈ Set.Ico (((0 : ℕ) : ℝ) / G) (((G : ℕ) : ℝ) / G) := by
        simpa [div_self hG0.ne'] using hκ i (Set.mem_univ i)
      have hu := Ico_subset_biUnion_Ico G (fun n : ℕ => (n : ℝ) / G) hmem
      simp only [Set.mem_iUnion, Finset.mem_range] at hu
      obtain ⟨n, hn, hni⟩ := hu
      exact ⟨n, hn, by simpa using hni⟩
    choose n hnG hnκ using hcoord
    let j : Fin 3 → Fin G := fun i => ⟨n i, hnG i⟩
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    intro i _
    exact hnκ i

lemma pairwiseDisjoint_gridCube (G : ℕ) :
    Pairwise (fun j l => Disjoint (gridCube G j) (gridCube G l)) := by
  intro j l hjl
  obtain ⟨i, hi⟩ : ∃ i, j i ≠ l i := by
    by_contra h
    push Not at h
    exact hjl (funext h)
  rw [Set.disjoint_left]
  intro κ hjκ hlκ
  have hj := hjκ i (Set.mem_univ i)
  have hl := hlκ i (Set.mem_univ i)
  change ((j i : ℕ) : ℝ) / G ≤ κ i ∧ κ i < ((((j i : ℕ) : ℝ) + 1) / G) at hj
  change ((l i : ℕ) : ℝ) / G ≤ κ i ∧ κ i < ((((l i : ℕ) : ℝ) + 1) / G) at hl
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · have hle : (((j i : ℕ) : ℝ) + 1) / G ≤ ((l i : ℕ) : ℝ) / G := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast Nat.succ_le_of_lt hlt
    exact (not_lt_of_ge hl.1) (hj.2.trans_le hle)
  · have hle : (((l i : ℕ) : ℝ) + 1) / G ≤ ((j i : ℕ) : ℝ) / G := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast Nat.succ_le_of_lt hgt
    exact (not_lt_of_ge hj.1) (hl.2.trans_le hle)

end ThermalCrystals
