module

public import ThermalCrystals.Defs

/-! # Moving occupations to integers

For real occupations with an integer total, two fractional entries can be shifted by opposite
amounts until one of them is an integer. The random occupations of the plane
waves are constructed by this step. -/

open Finset

@[expose] public noncomputable section

namespace ThermalCrystals.CanonicalOccupations

/-- The entries that are not integers. -/
def fractionalSites {ι : Type} [Fintype ι] (Z : ι → ℝ) : Finset ι :=
  univ.filter fun i => (⌊Z i⌋ : ℝ) ≠ Z i

/-- Add `t` to entry `i` and subtract `t` from entry `j`. -/
def pairShift {ι : Type} (X : ι → ℝ) (i j : ι) (t : ℝ) : ι → ℝ :=
  by
    classical
    exact fun k => X k + (if k = i then t else 0) - (if k = j then t else 0)

/-- Such a shift preserves the total. -/
theorem pairShift_sum {ι : Type} [Fintype ι] (X : ι → ℝ) (i j : ι) (t : ℝ) :
    (∑ k, pairShift X i j t k) = ∑ k, X k := by
  classical
  simp only [pairShift, sum_sub_distrib, sum_add_distrib]
  simp

/-- If the total is an integer and one entry is fractional, then so is another one. -/
theorem second_fractional_site {ι : Type} [Fintype ι] {X : ι → ℝ} {q : ℤ}
    (hsum : (∑ k, X k) = (q : ℝ)) {i : ι} (hi : (⌊X i⌋ : ℝ) ≠ X i) :
    ∃ j, j ≠ i ∧ (⌊X j⌋ : ℝ) ≠ X j := by
  classical
  by_contra h
  have hother : ∀ j, j ≠ i → (⌊X j⌋ : ℝ) = X j := by
    simpa only [not_exists, not_and, not_not] using h
  let z : ℤ := q - ∑ j ∈ univ.erase i, ⌊X j⌋
  have hrest : ((∑ j ∈ univ.erase i, ⌊X j⌋ : ℤ) : ℝ) =
      ∑ j ∈ univ.erase i, X j := by
    push_cast
    apply sum_congr rfl
    intro j hj
    exact hother j (mem_erase.mp hj).1
  have hz : (z : ℝ) = X i := by
    dsimp only [z]
    rw [Int.cast_sub, hrest]
    have he := sum_erase_add univ (fun j => X j) (mem_univ i)
    linarith
  apply hi
  rw [← hz]
  simp

/-- A number between the floor and the ceiling of an integer is that integer. -/
theorem integer_preserved {x y : ℝ}
    (h : (⌊x⌋ : ℝ) ≤ y ∧ y ≤ (⌈x⌉ : ℝ))
    (hx : (⌊x⌋ : ℝ) = x) : (⌊y⌋ : ℝ) = y := by
  have hc : ⌈x⌉ = ⌊x⌋ := by rw [← hx]; simp
  have hy : y = (⌊x⌋ : ℝ) := le_antisymm (by simpa only [hc] using h.2) h.1
  rw [hy]
  simp

/-- If all entries stay between their floors and ceilings and one fractional entry becomes an
integer, the number of fractional entries decreases. -/
theorem fractional_count_decreases {ι : Type} [Fintype ι] {X Y : ι → ℝ}
    (hb : ∀ k, (⌊X k⌋ : ℝ) ≤ Y k ∧ Y k ≤ (⌈X k⌉ : ℝ))
    {i : ι} (hi : (⌊X i⌋ : ℝ) ≠ X i) (hyi : (⌊Y i⌋ : ℝ) = Y i) :
    (fractionalSites Y).card < (fractionalSites X).card := by
  classical
  have hsub : fractionalSites Y ⊆ fractionalSites X := by
    intro k hk
    simp only [fractionalSites, mem_filter, mem_univ, true_and] at hk ⊢
    exact fun hx => hk (integer_preserved (hb k) hx)
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
  intro heq
  have hx : i ∈ fractionalSites X := by simp [fractionalSites, hi]
  have hy : i ∉ fractionalSites Y := by simp [fractionalSites, hyi]
  exact hy (heq.symm ▸ hx)

/-- Shift until the first of the two entries reaches an integer. The number of fractional entries
decreases. -/
theorem first_boundary_move {ι : Type} [Fintype ι] {X : ι → ℝ} {i j : ι}
    (hij : i ≠ j) (hi : (⌊X i⌋ : ℝ) ≠ X i) (hj : (⌊X j⌋ : ℝ) ≠ X j) :
    let p := min ((⌈X i⌉ : ℝ) - X i) (X j - (⌊X j⌋ : ℝ))
    0 < p ∧
    (∀ k, (⌊X k⌋ : ℝ) ≤ pairShift X i j p k ∧
      pairShift X i j p k ≤ (⌈X k⌉ : ℝ)) ∧
    (fractionalSites (pairShift X i j p)).card < (fractionalSites X).card := by
  classical
  dsimp only
  let p := min ((⌈X i⌉ : ℝ) - X i) (X j - (⌊X j⌋ : ℝ))
  have hli : (⌊X i⌋ : ℝ) ≤ X i := Int.floor_le _
  have hui : X i ≤ (⌈X i⌉ : ℝ) := Int.le_ceil _
  have hlj : (⌊X j⌋ : ℝ) ≤ X j := Int.floor_le _
  have huj : X j ≤ (⌈X j⌉ : ℝ) := Int.le_ceil _
  have his : X i < (⌈X i⌉ : ℝ) := lt_of_le_of_ne hui (by
    intro he
    apply hi
    rw [he]
    simp)
  have hjs : (⌊X j⌋ : ℝ) < X j := lt_of_le_of_ne hlj hj
  have hp : 0 < p := lt_min (sub_pos.mpr his) (sub_pos.mpr hjs)
  have hp1 : p ≤ (⌈X i⌉ : ℝ) - X i := min_le_left _ _
  have hp2 : p ≤ X j - (⌊X j⌋ : ℝ) := min_le_right _ _
  have hb : ∀ k, (⌊X k⌋ : ℝ) ≤ pairShift X i j p k ∧
      pairShift X i j p k ≤ (⌈X k⌉ : ℝ) := by
    intro k
    by_cases hki : k = i
    · subst k
      simp only [pairShift, ite_true, ite_eq_right hij, sub_zero]
      constructor <;> linarith
    · by_cases hkj : k = j
      · subst k
        simp only [pairShift, ite_eq_right hij.symm, ite_true, add_zero]
        constructor <;> linarith
      · simp only [pairShift, ite_eq_right hki, ite_eq_right hkj, add_zero, sub_zero]
        exact ⟨Int.floor_le _, Int.le_ceil _⟩
  refine ⟨hp, hb, ?_⟩
  rcases le_total ((⌈X i⌉ : ℝ) - X i) (X j - (⌊X j⌋ : ℝ)) with hle | hle
  · apply fractional_count_decreases hb hi
    have he : pairShift X i j p i = (⌈X i⌉ : ℝ) := by
      simp only [pairShift, ite_true, ite_eq_right hij, sub_zero, p, min_eq_left hle]
      ring
    rw [he]
    simp
  · apply fractional_count_decreases hb hj
    have he : pairShift X i j p j = (⌊X j⌋ : ℝ) := by
      simp only [pairShift, ite_eq_right hij.symm, ite_true, add_zero, p, min_eq_right hle]
      ring
    rw [he]
    simp

end ThermalCrystals.CanonicalOccupations
